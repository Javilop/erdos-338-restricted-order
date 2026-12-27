import BinaryProduct
import BinaryRound
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Descent for the sum of two norms of discriminant -7.
    We use Lagrange's least-multiplier scheme (compare Mathlib's
    SumFourSquares), but nearest-point rounding by itself costs 8/7.
    On an odd modulus a second try with twice the vector repairs this. -/
namespace Erdos338.Binary.Seven
set_option autoImplicit false

private lemma initial {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ, m < p ∧ 0 < m ∧ Rep ((m : ℤ)*p) := by
  have two := hp.two_le
  by_cases small : p ≤ 3
  · rcases (by omega : p = 2 ∨ p = 3) with rfl|rfl
    · exact ⟨1,by decide,by decide,0,1,0,0,rfl⟩
    · exact ⟨1,by decide,by decide,0,1,1,0,rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,ha,hb,h⟩ := Nat.sq_add_sq_zmodEq p (-7)
  obtain ⟨m,hm⟩ := h.symm.dvd
  have ap : 2*(a : ℤ) ≤ p := by omega
  have bp : 2*(b : ℤ) ≤ p := by omega
  have eh : (a : ℤ)^2 + (b : ℤ)^2 + 7 = m*(p : ℤ) := by
    rw [mul_comm m]; exact hm
  have pos : 0 < m := by
    apply pos_of_mul_pos_left _ (Int.natCast_nonneg p)
    rw [← eh]
    positivity
  have lt : m < p := by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg p)
    rw [← eh]
    nlinarith [mul_nonneg (sub_nonneg.mpr ap) (show (0 : ℤ) ≤ p + 2*(a : ℤ) by omega),
      mul_nonneg (sub_nonneg.mpr bp) (show (0 : ℤ) ≤ p + 2*(b : ℤ) by omega),
      show (4 : ℤ) ≤ p by omega]
  refine ⟨m.toNat,by omega,by omega,(a : ℤ)-1,2,b,0,?_⟩
  rw [Int.toNat_of_nonneg pos.le, ← eh]
  unfold Q value
  ring

private lemma round_pair (m a b c d : ℤ) (hm : 0 < m) :
    ∃ k x y z w : ℤ, (k = 1 ∨ k = 2) ∧ x ≡ k*a [ZMOD m] ∧ y ≡ k*b [ZMOD m] ∧
       z ≡ k*c [ZMOD m] ∧ w ≡ k*d [ZMOD m] ∧ Q x y z w < m^2 := by
  obtain ⟨x,y,hx,hy,hxy,alt⟩ := round_one m a b hm
  obtain ⟨z,w,hz,hw,hzw,alt'⟩ := round_one m c d hm
  by_cases h : Q x y z w < m^2
  · exact ⟨1,x,y,z,w,.inl rfl,by simpa,by simpa,by simpa,by simpa,h⟩
  unfold Q at h
  obtain ⟨u,v,hu,hv,huv⟩ := alt (by linarith)
  obtain ⟨s,t,hs,ht,hst⟩ := alt' (by linarith)
  exact ⟨2,u,v,s,t,.inr rfl,hu,hv,hs,ht,by unfold Q; linarith⟩

private lemma common_divisor {a b c d p m : ℤ} (hm : 0 < m) (h : Q a b c d = m*p)
    (ha : m ∣ a) (hb : m ∣ b) (hc : m ∣ c) (hd : m ∣ d) : m ∣ p := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨k,rfl⟩ := hc
  obtain ⟨l,rfl⟩ := hd
  refine ⟨Q i j k l,mul_left_cancel₀ hm.ne' ?_⟩
  rw [← h]
  unfold Q value
  ring

private lemma strict {a b c d x y z w p m k : ℤ} (hm : 0 < m)
    (nd : ¬m ∣ p) (cop : IsCoprime m k) (h : Q a b c d = m*p)
    (hx : x ≡ k*a [ZMOD m]) (hy : y ≡ k*b [ZMOD m])
    (hz : z ≡ k*c [ZMOD m]) (hw : w ≡ k*d [ZMOD m]) :
    0 < Q x y z w := by
  by_contra! h0
  have sq : (2*x+y)^2 + 7*y^2 + (2*z+w)^2 + 7*w^2 ≤ 0 := by
    unfold Q value at h0
    linear_combination 4*h0
  have sy := sq_nonneg (2*x+y)
  have sw := sq_nonneg (2*z+w)
  have ey : y = 0 := by nlinarith
  have ew : w = 0 := by nlinarith
  have ex : x = 0 := by rw [ey, ew] at sq; nlinarith
  have ez : z = 0 := by rw [ey, ew] at sq; nlinarith
  subst x y z w
  exact nd (common_divisor hm h (cop.dvd_of_dvd_mul_left (hx.dvd_iff.mp (dvd_zero _)))
    (cop.dvd_of_dvd_mul_left (hy.dvd_iff.mp (dvd_zero _)))
    (cop.dvd_of_dvd_mul_left (hz.dvd_iff.mp (dvd_zero _)))
    (cop.dvd_of_dvd_mul_left (hw.dvd_iff.mp (dvd_zero _))))

private lemma f_congr {m x y a b : ℤ} (hx : x ≡ a [ZMOD m]) (hy : y ≡ b [ZMOD m]) :
    value 1 1 2 x y ≡ value 1 1 2 a b [ZMOD m] := by
  unfold value
  simp only [one_mul]
  exact ((hx.pow 2).add (hx.mul hy)).add ((hy.pow 2).mul_left 2)

private lemma next_multiple {m p : ℤ} (hm : 0 < m) (nd : ¬m ∣ p)
    (odd : IsCoprime m 2) (mul : Rep (m*p)) :
    ∃ l : ℤ, 0 < l ∧ l < m ∧ Rep (l*p) := by
  obtain ⟨a,b,c,d,h⟩ := mul
  obtain ⟨k,x,y,z,w,hk,hx,hy,hz,hw,lt⟩ := round_pair m a b c d hm
  have cop : IsCoprime m k := by
    rcases hk with rfl|rfl
    · exact ⟨0,1,by ring⟩
    · exact odd
  have pos := strict hm nd cop h hx hy hz hw
  have dvd : m ∣ Q x y z w := by
    apply ((f_congr hx hy).add (f_congr hz hw)).dvd_iff.mpr
    refine ⟨p*k^2, ?_⟩
    unfold Q value at h
    unfold value
    linear_combination k^2*h
  obtain ⟨l,hl⟩ := dvd
  rw [hl] at pos lt
  rw [pow_two] at lt
  exact ⟨l, (mul_pos_iff_of_pos_left hm).mp pos, lt_of_mul_lt_mul_left lt hm.le,
    descend hm h hl hx hy hz hw⟩

theorem prime_rep (p : ℕ) (hp : p.Prime) : Rep p := by
  classical
  obtain ⟨m,⟨hmp,hpos,mul⟩,minimal⟩ := Nat.findX (initial hp)
  by_cases one : m = 1
  · simpa [one] using mul
  exfalso
  have nd : ¬(m : ℤ) ∣ (p : ℤ) :=
    fun h => one ((Nat.prime_def_lt.mp hp).2 m hmp (Int.natCast_dvd_natCast.mp h))
  have odd : IsCoprime (m : ℤ) 2 := by
    by_cases h : 2 ∣ m
    · obtain ⟨n,e⟩ := h
      exfalso
      apply minimal n (by omega)
      refine ⟨by omega,by omega,halve ?_⟩
      rw [e, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at mul
      exact mul
    · refine ⟨1,-((m : ℤ)/2), ?_⟩
      omega
  obtain ⟨l,pos,lt,rep⟩ := next_multiple (by omega) nd odd mul
  apply minimal l.toNat (by omega)
  exact ⟨by omega,by omega,by rwa [Int.toNat_of_nonneg pos.le]⟩

/-- An elementary universality proof for the quaternary form of level 7. -/
theorem universal : DoubleUniversal 1 2 := by
  intro n
  change Rep (n : ℤ)
  induction n using Nat.recOnMul with
  | zero => exact ⟨0,0,0,0,rfl⟩
  | one => exact ⟨1,0,0,0,rfl⟩
  | prime p hp => exact prime_rep p hp
  | mul m n hm hn =>
    rw [Nat.cast_mul]
    exact rep_mul hm hn

theorem orders112 :
    (basisOrder (values 1 1 2), restrictedOrder (values 1 1 2)) = (2,2) :=
  orders112_of_universal universal

end Erdos338.Binary.Seven
