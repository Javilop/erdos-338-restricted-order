import BinaryHalve
import BinaryGrid
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.RingTheory.Coprime.Lemmas

/-! Lagrange descent for the doubles of discriminants -3 and -11.
A multiplier k in 1,...,5 need not be invertible modulo m.
When all four rounded entries vanish, the unrounded vector divided
by m already gives a smaller positive multiple. -/
namespace Erdos338.Binary.Eisen
set_option autoImplicit false

variable {u : ℤ}

private lemma initial (hu : u = 1 ∨ u = 3) {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ, m < p ∧ 0 < m ∧ Rep u ((m : ℤ)*p) := by
  have two := hp.two_le
  by_cases small : p ≤ 4
  · rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl|rfl|rfl
    · exact ⟨1,by decide,by decide,1,0,1,0,by unfold Q value; norm_num⟩
    · rcases hu with rfl|rfl
      · exact ⟨1,by decide,by decide,1,1,0,0,rfl⟩
      · exact ⟨1,by decide,by decide,0,1,0,0,rfl⟩
    · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
  have : Fact p.Prime := ⟨hp⟩
  let D := 4*u-1
  have dp : 0 < D := by unfold D; omega
  have dt : D ≤ 11 := by unfold D; omega
  obtain ⟨a,b,ha,hb,h⟩ := Nat.sq_add_sq_zmodEq p (-D)
  obtain ⟨m,hm⟩ := h.symm.dvd
  have ap : 2*(a : ℤ) ≤ p := by omega
  have bp : 2*(b : ℤ) ≤ p := by omega
  have eh : (a : ℤ)^2 + (b : ℤ)^2 + D = m*(p : ℤ) := by
    rw [mul_comm m]; simpa only [sub_neg_eq_add] using hm
  have pos : 0 < m := by
    apply pos_of_mul_pos_left _ (Int.natCast_nonneg p)
    rw [← eh]
    positivity
  have lt : m < p := by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg p)
    rw [← eh]
    nlinarith [mul_nonneg (sub_nonneg.mpr ap) (show (0 : ℤ) ≤ p + 2*(a : ℤ) by omega),
      mul_nonneg (sub_nonneg.mpr bp) (show (0 : ℤ) ≤ p + 2*(b : ℤ) by omega),
      show (5 : ℤ) ≤ p by omega]
  refine ⟨m.toNat,by omega,by omega,(a : ℤ)-1,2,b,0,?_⟩
  rw [Int.toNat_of_nonneg pos.le, ← eh]
  unfold Q value D
  ring

private lemma vanish {x y z w : ℤ} (hu : u = 1 ∨ u = 3) (h : Q u x y z w ≤ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have sq : (2*x+y)^2 + 3*y^2 + (2*z+w)^2 + 3*w^2 ≤ 0 := by
    unfold Q value at h
    rcases hu with rfl|rfl <;> nlinarith [sq_nonneg y,sq_nonneg w]
  have ey : y = 0 := by nlinarith [sq_nonneg (2*x+y),sq_nonneg (2*z+w),sq_nonneg w]
  have ew : w = 0 := by nlinarith [sq_nonneg (2*x+y),sq_nonneg (2*z+w),sq_nonneg y]
  rw [ey,ew] at sq
  exact ⟨by nlinarith [sq_nonneg z],ey,by nlinarith [sq_nonneg x],ew⟩

private lemma scale_down {a b c d m k : ℤ} {p : ℕ} (hp : p.Prime)
    (hm : 0 < m) (mp : m < p) (hk : 0 < k) (km : k < m)
    (h : Q u a b c d = m*p)
    (ha : m ∣ k*a) (hb : m ∣ k*b) (hc : m ∣ k*c) (hd : m ∣ k*d) :
    ∃ l : ℤ, 0 < l ∧ l < m ∧ Rep u (l*p) := by
  obtain ⟨x,ex⟩ := ha
  obtain ⟨y,ey⟩ := hb
  obtain ⟨z,ez⟩ := hc
  obtain ⟨w,ew⟩ := hd
  have id : m * Q u x y z w = k^2*(p : ℤ) := by
    apply mul_left_cancel₀ hm.ne'
    calc
      _ = Q u (m*x) (m*y) (m*z) (m*w) := by unfold Q value; ring
      _ = k^2 * Q u a b c d := by rw [← ex,← ey,← ez,← ew]; unfold Q value; ring
      _ = _ := by rw [h]; ring
  have P := Nat.prime_iff_prime_int.mp hp
  have div : (p : ℤ) ∣ Q u x y z w :=
    (P.dvd_or_dvd (show (p : ℤ) ∣ m*Q u x y z w by rw [id]; exact dvd_mul_left _ _)).resolve_left
      (fun e => mp.not_ge (Int.le_of_dvd hm e))
  obtain ⟨l,hl⟩ := div
  have e : m*l = k^2 := by
    apply mul_right_cancel₀ P.ne_zero
    rw [mul_assoc, mul_comm l (p : ℤ), ← hl, id]
  have pos : 0 < l := pos_of_mul_pos_right (by rw [e]; positivity : 0 < m*l) hm.le
  refine ⟨l,pos,lt_of_mul_lt_mul_left ?_ hm.le,x,y,z,w,hl.trans (mul_comm _ _)⟩
  rw [e,← pow_two]
  exact pow_lt_pow_left₀ km hk.le (by decide)

private lemma round {a b c d m : ℤ} (hu : u = 1 ∨ u = 3)
    (hm : 1 < m) (parity : u = 3 → ¬ 2 ∣ m) (div : m ∣ Q u a b c d) :
    ∃ k x y z w : ℤ, 0 < k ∧ k < m ∧
      x ≡ k*a [ZMOD m] ∧ y ≡ k*b [ZMOD m] ∧ z ≡ k*c [ZMOD m] ∧ w ≡ k*d [ZMOD m] ∧
      Q u x y z w < m^2 := by
  rcases hu with rfl|rfl
  · obtain ⟨x,y,z,w,hx,hy,hz,hw,g⟩ := round_small3 m a b c d (by omega)
    exact ⟨1,x,y,z,w,by decide,hm,by simpa,by simpa,by simpa,by simpa,g⟩
  have odd := parity rfl
  rcases (by omega : m = 3 ∨ m = 5 ∨ 5 < m) with rfl | rfl | big
  · obtain ⟨x,y,z,w,hx,hy,hz,hw,g⟩ := round_mod3 a b c d div
    exact ⟨1,x,y,z,w,by decide,hm,by simpa,by simpa,by simpa,by simpa,g⟩
  · obtain ⟨k,x,y,z,w,hk,hx,hy,hz,hw,g⟩ := round_mod5 a b c d
    exact ⟨k,x,y,z,w,by omega,by omega,hx,hy,hz,hw,g⟩
  · obtain ⟨k,x,y,z,w,hk,k5,hx,hy,hz,hw,g⟩ := round_big m a b c d (by omega)
    exact ⟨k,x,y,z,w,by omega,by omega,hx,hy,hz,hw,g⟩

private lemma next_multiple (hu : u = 1 ∨ u = 3) {m : ℤ} {p : ℕ} (hp : p.Prime)
    (hm : 1 < m) (mp : m < p) (parity : u = 3 → ¬2 ∣ m) (mul : Rep u (m*p)) :
    ∃ l : ℤ, 0 < l ∧ l < m ∧ Rep u (l*p) := by
  obtain ⟨a,b,c,d,h⟩ := mul
  have pos : 0 < m := by omega
  obtain ⟨k,x,y,z,w,hk,km,hx,hy,hz,hw,lt⟩ := round hu hm parity ⟨p,h⟩
  by_cases qpos : 0 < Q u x y z w
  · have dvd : m ∣ Q u x y z w := by
      apply ((val_congr hx hy).add (val_congr hz hw)).dvd_iff.mpr
      refine ⟨p*k^2, ?_⟩
      unfold Q value at h
      unfold value
      linear_combination k^2*h
    obtain ⟨l,hl⟩ := dvd
    rw [hl] at qpos lt
    rw [pow_two] at lt
    exact ⟨l, (mul_pos_iff_of_pos_left pos).mp qpos, lt_of_mul_lt_mul_left lt pos.le,
      descend pos h hl hx hy hz hw⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := vanish hu (le_of_not_gt qpos)
  exact scale_down hp pos mp hk km h (hx.dvd_iff.mp (dvd_zero _)) (hy.dvd_iff.mp (dvd_zero _))
    (hz.dvd_iff.mp (dvd_zero _)) (hw.dvd_iff.mp (dvd_zero _))

theorem prime_rep (hu : u = 1 ∨ u = 3) (p : ℕ) (hp : p.Prime) : Rep u p := by
  classical
  obtain ⟨m,⟨hmp,hpos,mul⟩,minimal⟩ := Nat.findX (initial hu hp)
  by_cases one : m = 1
  · simpa [one] using mul
  exfalso
  have parity : u = 3 → ¬ 2 ∣ (m : ℤ) := by
    rintro rfl h
    obtain ⟨n,e⟩ : 2 ∣ m := by omega
    apply minimal n (by omega)
    refine ⟨by omega,by omega,halve11 ?_⟩
    rw [e, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at mul
    exact mul
  obtain ⟨l,pos,lt,rep⟩ := next_multiple hu hp (by omega) (by omega) parity mul
  apply minimal l.toNat (by omega)
  exact ⟨by omega,by omega,by rwa [Int.toNat_of_nonneg pos.le]⟩

theorem universal (hu : u = 1 ∨ u = 3) : DoubleUniversal 1 u := by
  intro n
  change Rep u (n : ℤ)
  induction n using Nat.recOnMul with
  | zero => exact ⟨0,0,0,0,by unfold Q value; norm_num⟩
  | one => exact ⟨1,0,0,0,by unfold Q value; norm_num⟩
  | prime p hp => exact prime_rep hu p hp
  | mul m n hm hn =>
    rw [Nat.cast_mul]
    exact rep_mul hm hn

private theorem to_diag (x y : ℤ) :
    ∃ a b : ℤ, value 1 0 3 a b = value 1 1 1 x y := by
  by_cases hy : 2 ∣ y
  · obtain ⟨b,rfl⟩ := hy
    exact ⟨x+b,b,by unfold value; ring⟩
  by_cases hx : 2 ∣ x
  · obtain ⟨b,rfl⟩ := hx
    exact ⟨y+b,b,by unfold value; ring⟩
  obtain ⟨b,hb⟩ : 2 ∣ x+y := by omega
  exact ⟨-x+b,b,by rw [show y = 2*b-x by omega]; unfold value; ring⟩

theorem universal103 : DoubleUniversal 0 3 := by
  intro n
  obtain ⟨x,y,z,w,e⟩ := universal (u := 1) (.inl rfl) n
  obtain ⟨a,b,g⟩ := to_diag x y
  obtain ⟨c,d,h⟩ := to_diag z w
  exact ⟨a,b,c,d,by rwa [g,h]⟩

end Erdos338.Binary.Eisen
