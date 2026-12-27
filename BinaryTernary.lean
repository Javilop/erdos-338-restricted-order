import BinaryPlane
import BinaryThreeChart
import BinaryLegendre
import BinaryNecessary
import BinaryTestTwo

namespace Erdos338.Binary
open Sphere Filter
set_option autoImplicit false

variable {A B C d M t L : ℤ}

private theorem ternary_target (cop : IsCoprime A t)
    {x : Vec ℤ} (hx : q x ≡ t^2 [ZMOD A]) (x3 : x 3 = 0) :
    ∃ r : Vec ℤ, q r ≡ 1 [ZMOD A] ∧ r 3 = 0 ∧ ∀ i, t*r i ≡ x i [ZMOD A] := by
  obtain ⟨u,v,h⟩ := cop
  have vt : v*t ≡ 1 [ZMOD A] := Int.modEq_iff_dvd.mpr ⟨u, by linear_combination -h⟩
  refine ⟨fun i => v*x i, ?_, by simp [x3], ?_⟩
  · rw [scale_q]
    apply (hx.mul_left (v^2)).trans
    rw [← mul_pow]
    simpa using vt.pow 2
  · intro i
    change t*(v*x i) ≡ x i [ZMOD A]
    rw [← mul_assoc, mul_comm t v]
    simpa using vt.mul_right (x i)

/-- The last coordinate is an auxiliary zero, never counted in the sumset. -/
private theorem ternary_transfer (hL : 0 < L) (hd : 0 < d)
    (identity : ∀ u v : ℤ, L * value A B C u v = (M*u+t*v)^2 + d*v^2)
    {x y : Vec ℤ} (x3 : x 3 = 0) (y3 : y 3 = 0) (sep : DistinctThree d x y)
    (con : ∀ i, t*y i ≡ x i [ZMOD M]) {n : ℕ} (tot : q x + d*q y = L*n) :
    ∃ F : Finset ℕ, (∀ z ∈ F, z ∈ values A B C) ∧ F.card = 3 ∧ ∑ z ∈ F, z = n := by
  choose w hw using fun i => (con i).dvd
  let I := Finset.univ.erase (3 : Fin 4)
  have ne (i : Fin 4) (hi : i ∈ I) : i ≠ 3 := (Finset.mem_erase.mp hi).1
  let v (i : Fin 4) := (value A B C (w i) (y i)).toNat
  have calcV (i : Fin 4) : L * value A B C (w i) (y i) = valNum d x y i := by
    have e : x i = M * w i + t * y i := by linarith only [hw i]
    rw [identity, ← e, valNum]
  have pos (i : Fin 4) (hi : i ∈ I) : 0 < value A B C (w i) (y i) := by
    apply (mul_pos_iff_of_pos_left hL).mp
    rw [calcV]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero (sep.1 i (ne i hi))))
  have eq (i : Fin 4) (hi : i ∈ I) : L * (v i : ℤ) = valNum d x y i := by
    unfold v
    rw [Int.toNat_of_nonneg (pos i hi).le, calcV]
  have inj : Set.InjOn v ↑I := by
    intro i hi j hj h
    apply sep.2 i j (ne i hi) (ne j hj)
    rw [← eq i hi, ← eq j hj, h]
  refine ⟨I.image v, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have p := pos i hi
    exact ⟨by unfold v; omega, w i, y i, (Int.toNat_of_nonneg p.le).symm⟩
  · rw [Finset.card_image_of_injOn inj]
    decide
  · rw [Finset.sum_image inj]
    apply Int.natCast_inj.mp
    apply mul_left_cancel₀ hL.ne'
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_congr rfl eq]
    have aux := Finset.sum_erase_add Finset.univ (valNum d x y)
      (Finset.mem_univ (3 : Fin 4))
    have z : valNum d x y 3 = 0 := by simp [valNum,x3,y3]
    rw [z, add_zero] at aux
    unfold I
    rw [aux]
    simp only [valNum, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact tot

private theorem ternary_step (hL : 0 < L) (hd : 0 < d)
    (identity : ∀ u v : ℤ, L * value A B C u v = (M*u+t*v)^2 + d*v^2)
    (divL : A ∣ L) (disc : A ∣ d+t^2) (cop : IsCoprime A t)
    {m s : ℤ} (am : A ∣ m) (hs : s ≡ 1 [ZMOD m])
    {w x : Vec ℤ} (hw : ∀ i, w i ≡ axis 0 i [ZMOD m]) (x3 : x 3 = 0)
    {n : ℕ} (tot : q x = L*(n : ℤ) - d*(s^2*q w))
    (lift : ∀ r : Vec ℤ, q r ≡ 1 [ZMOD A] → r 3 = 0 →
      ∃ y : Vec ℤ, q y = s^2*q w ∧ (∀ i, y i ≡ r i [ZMOD A]) ∧ y 3 = 0 ∧
        (∀ i, y i ≡ w i [ZMOD 2]) ∧ DistinctThree d x y)
    (patch : ∀ i b, b ≡ w i [ZMOD 2] → t*b ≡ x i [ZMOD A] → t*b ≡ x i [ZMOD M]) :
    ∃ F : Finset ℕ, (∀ z ∈ F, z ∈ values A B C) ∧ F.card = 3 ∧ ∑ z ∈ F, z = n := by
  have hwq : q w ≡ 1 [ZMOD m] := by simpa only [axis_q] using q_congr hw
  have u : s^2*q w ≡ 1 [ZMOD A] := by
    simpa using Int.ModEq.of_dvd am ((hs.pow 2).mul hwq)
  have qt : q x ≡ t^2 [ZMOD A] := by
    rw [tot]
    calc
      _ ≡ L*(n : ℤ) - d*1 [ZMOD A] := (Int.ModEq.refl _).sub (u.mul_left d)
      _ ≡ t^2 [ZMOD A] := by
        apply Int.modEq_iff_dvd.mpr
        convert dvd_sub disc (dvd_mul_of_dvd_left divL (n : ℤ)) using 1
        ring
  obtain ⟨r, hr, r3, c⟩ := ternary_target cop qt x3
  obtain ⟨y,hy,yr,y3,y2,sep⟩ := lift r hr r3
  apply ternary_transfer hL hd identity x3 y3 sep
    (fun i => patch i (y i) (y2 i) (((yr i).mul_left t).trans (c i)))
  rw [tot, hy, sub_add_cancel]

private lemma odd_square4 {u : ℤ} (hu : u % 2 = 1) : u^2 ≡ 1 [ZMOD 4] := by
  obtain ⟨v,hv⟩ : ∃ v, u = 2*v+1 := ⟨u/2, by omega⟩
  exact Int.modEq_iff_dvd.mpr ⟨-v^2-v,by rw [hv]; ring⟩

private lemma not_even {u : ℤ} (hu : IsCoprime u 2) : u%2 = 1 := by
  by_contra h
  obtain ⟨b,e⟩ : 2 ∣ u := by omega
  obtain ⟨x,y,hxy⟩ := hu
  rw [e, ← mul_assoc, mul_comm x 2, mul_assoc] at hxy
  omega

private lemma choose_seed {m T : ℤ} (om : IsCoprime m 2) (lo : 1 ≤ T) (hi : T ≤ 3) :
    ∃ w : Vec ℤ, (∀ i, w i ≡ axis 0 i [ZMOD m]) ∧ w 3 = 0 ∧
      q w ≡ T [ZMOD 4] ∧ q w ≤ 1 + 2*m^2 := by
  have h := odd_square4 (not_even om)
  have m0 : m ≡ 0 [ZMOD m] := by simp [Int.ModEq]
  have z := sq_nonneg m
  rcases (show T=1 ∨ T=2 ∨ T=3 by omega) with rfl|rfl|rfl
  · exact ⟨axis 0, fun _ => Int.ModEq.refl _, by simp [axis],
      by rw [axis_q], by rw [axis_q]; omega⟩
  · refine ⟨![1,m,0,0], ?_, rfl, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [axis, m0]
    · simpa [q, Fin.sum_univ_four] using h.add_left 1
    · simp [q, Fin.sum_univ_four]; omega
  · refine ⟨![1,m,m,0], ?_, rfl, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [axis, m0]
    · simpa [q, Fin.sum_univ_four] using (h.add_left 1).add h
    · simp [q, Fin.sum_univ_four]; omega

private theorem even_three (ha : 0 < A) (odd : IsCoprime A 2) (cop : IsCoprime A t)
    (hd : 0 < d) (disc : d = A*C-t^2) (ex : ¬8 ∣ d) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Finset ℕ, (∀ z ∈ F, z ∈ values A (2*t) C) ∧
      F.card = 3 ∧ ∑ z ∈ F, z = n := by
  obtain ⟨m,s,_,am,om,hs,s2,lift⟩ := plane_lift ha odd hd
  refine eventually_atTop.mpr ⟨(d*(s^2*(1+2*m^2))).toNat, ?_⟩
  intro n hn
  obtain ⟨T,lo,hi,ok⟩ := three_select_short (A*n) d ex
  obtain ⟨w,hw,w3,wt,wle⟩ := choose_seed om lo hi
  have large : 0 ≤ A*(n : ℤ) - d*(s^2*q w) := by
    apply sub_nonneg.mpr
    calc
      _ ≤ d*(s^2*(1+2*m^2)) := by gcongr
      _ ≤ (n : ℤ) := by omega
      _ ≤ A*(n : ℤ) := by nlinarith [show 1 ≤ A by omega, Int.natCast_nonneg n]
  have u : s^2*q w ≡ T [ZMOD 4] := by
    simpa using (odd_square4 s2).mul wt
  obtain ⟨x,y,z,eq⟩ := ok _ u large
  let X : Vec ℤ := ![x,y,z,0]
  have xs : q X = A*(n : ℤ) - d*(s^2*q w) := by
    simpa [X, q, Fin.sum_univ_four] using eq
  have id (a b : ℤ) : A * value A (2*t) C a b = (A*a+t*b)^2 + d*b^2 := by
    rw [disc, value]; ring
  exact ternary_step ha hd id (dvd_refl _) ⟨C,by rw [disc]; ring⟩ cop am hs hw rfl xs
    (lift w hw w3 X) (fun _ _ _ h => h)

private theorem odd_three (ha : 0 < A) (odd : IsCoprime A 2) (cop : IsCoprime A B)
    (hd : 0 < d) (disc : d = 4*A*C-B^2) (bo : B%2 = 1) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Finset ℕ, (∀ z ∈ F, z ∈ values A B C) ∧
      F.card = 3 ∧ ∑ z ∈ F, z = n := by
  obtain ⟨m,s,_,am,_,hs,s2,lift⟩ := plane_lift ha odd hd
  refine eventually_atTop.mpr ⟨(d*s^2).toNat, ?_⟩
  intro n hn
  have large : 0 ≤ 4*A*(n : ℤ) - d*s^2 := by
    have le : d*s^2 ≤ (n : ℤ) := by omega
    nlinarith [show 1 ≤ A by omega, Int.natCast_nonneg n]
  have congr : (4*A*(n : ℤ) - d*s^2) % 4 = 1 := by
    have h : d ≡ -1 [ZMOD 4] := by
      apply Int.modEq_iff_dvd.mpr
      have b := (odd_square4 bo).dvd
      rw [disc]
      obtain ⟨k,hk⟩ := b
      exact ⟨-k-A*C,by linear_combination -hk⟩
    have h' : (d*s^2)%4 = (-1*1 : ℤ)%4 := h.mul (odd_square4 s2)
    rw [mul_assoc]
    omega
  obtain ⟨x,y,z,eq,ox,ey,ez⟩ := three_odd _ congr large
  let X : Vec ℤ := ![x,y,z,0]
  let w : Vec ℤ := axis 0
  have hw (i) : w i ≡ axis 0 i [ZMOD m] := Int.ModEq.refl _
  have xs : q X = 4*A*(n : ℤ) - d*(s^2*q w) := by
    rw [show q w = 1 from axis_q _,mul_one]
    simpa [X, q, Fin.sum_univ_four] using eq
  have id (a b : ℤ) : 4*A * value A B C a b = (2*A*a+B*b)^2 + d*b^2 := by
    rw [disc,value]; ring
  have xb (i : Fin 4) : B*w i ≡ X i [ZMOD 2] := by
    fin_cases i <;> simp [X,w,axis,Int.ModEq,bo,ox,ey,ez]
  apply ternary_step (by omega : 0 < 4*A) hd id (dvd_mul_left _ _)
    ⟨4*C, by rw [disc]; ring⟩ cop am hs hw rfl xs
    (lift w hw (by simp [w,axis]) X)
  intro i b h2 hA
  exact Int.modEq_iff_dvd.mpr (odd.symm.mul_dvd
    (((h2.mul_left _).trans (xb i)).dvd) hA.dvd)

/-- Three distinct positive values suffice unless the discriminant magnitude
is a multiple of 32. The three-square theorem is used on the first vector.
The second vector separates all contributions while keeping the needed
congruences and length. -/
theorem exact_three {a b c : ℤ} (pos : Positive a b c) (pr : Primitive a b c)
    (hd : ¬32 ∣ 4*a*c-b^2) :
    ∀ᶠ n : ℕ in atTop, ∃ F : Finset ℕ, (∀ z ∈ F, z ∈ values a b c) ∧
      F.card = 3 ∧ ∑ z ∈ F, z = n := by
  obtain ⟨A,B,C,p,o,h,e,sub⟩ := three_chart pos pr
  rw [← e] at hd
  suffices z : ∀ᶠ n : ℕ in atTop, ∃ F : Finset ℕ, (∀ z ∈ F, z ∈ values A B C) ∧
      F.card = 3 ∧ ∑ z ∈ F, z = n by
    filter_upwards [z] with n hn
    obtain ⟨F,hF,hc,he⟩ := hn
    exact ⟨F,fun z hz => sub (hF z hz),hc,he⟩
  by_cases be : 2 ∣ B
  · obtain ⟨t,rfl⟩ := be
    apply even_three p.1 o (h.of_isCoprime_of_dvd_right (dvd_mul_left _ _))
      (d := A*C-t^2) (by nlinarith [p.2]) rfl
    rintro ⟨k,hk⟩
    exact hd ⟨k,by linear_combination 4*hk⟩
  exact odd_three p.1 o h (sub_pos.mpr p.2) rfl (by omega)

private theorem ordinary_below (V : Set ℕ) : basisOrder V ≤ restrictedOrder V := by
  refine le_iInf fun h => le_iInf fun hr => ?_
  have ho : HasOrder V h := by
    filter_upwards [hr] with n hn
    obtain ⟨s,hs,hc,he⟩ := hn
    exact ⟨s.val,hs,hc,(Finset.sum_val s).trans he⟩
  exact iInf_le_of_le h (iInf_le_of_le ho le_rfl)

theorem upper_three {a b c : ℤ} (pos : Positive a b c) (pr : Primitive a b c)
    (hd : ¬32 ∣ 4*a*c-b^2) : restrictedOrder (values a b c) ≤ 3 := by
  have hr : HasRestrictedOrder (values a b c) 3 := by
    filter_upwards [exact_three pos pr hd] with n hn
    obtain ⟨s,hs,hc,he⟩ := hn
    exact ⟨s,hs,hc.le,he⟩
  exact iInf_le_of_le 3 (iInf_le_of_le hr (by decide))

theorem classification_three (a b c : ℤ) (r : Reduced a b c) (pr : Primitive a b c)
    (h7 : (a,b,c) ∉ seven) (h3 : (a,b,c) ∉ three) (hd : ¬32 ∣ 4*a*c-b^2) :
    (basisOrder (values a b c), restrictedOrder (values a b c)) = table a b c := by
  have pos : Positive a b c := by
    obtain ⟨ha,hb,hba,hac⟩ := r
    exact ⟨ha, by nlinarith⟩
  rw [table, ite_eq_right h7, ite_eq_right h3, ite_eq_right hd]
  have up := upper_three pos pr hd
  have lo := lower_three r pr h7 h3
  have mid := ordinary_below (values a b c)
  exact Prod.ext (le_antisymm (mid.trans up) lo) (le_antisymm up (lo.trans mid))

theorem classification_outside_seven (a b c : ℤ) (r : Reduced a b c) (pr : Primitive a b c)
    (h7 : (a,b,c) ∉ seven) :
    (basisOrder (values a b c), restrictedOrder (values a b c)) = table a b c := by
  by_cases h3 : (a,b,c) ∈ three
  · exact classification_two a b c h3
  by_cases hd : 32 ∣ 4*a*c-b^2
  · exact classification_four a b c r pr hd
  exact classification_three a b c r pr h7 h3 hd

def FinalSeven : Prop :=
  ∀ a b c : ℤ, Reduced a b c → Primitive a b c → (a,b,c) ∈ seven →
    (basisOrder (values a b c), restrictedOrder (values a b c)) = (2,3)

theorem classification_iff_seven : Classification ↔ FinalSeven := by
  constructor
  · intro h a b c r p h7
    simpa only [table, ite_eq_left h7] using h a b c r p
  intro h a b c r p
  by_cases h7 : (a,b,c) ∈ seven
  · rw [table, ite_eq_left h7]
    exact h a b c r p h7
  exact classification_outside_seven a b c r p h7

theorem prefix_seven (H : FinalSeven) {V : Set ℕ} (f : Family V) :
    basisOrder V ≠ restrictedOrder V ↔ initial V 11 ∈ rows :=
  prefix_iff (classification_iff_seven.mpr H) f

end Erdos338.Binary
