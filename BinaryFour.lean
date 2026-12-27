import BinarySeparate
import BinaryChart

/-! The discriminant branch with 32 dividing 4ac-b², without Classification. -/
namespace Erdos338.Binary
open Sphere Filter
set_option autoImplicit false

variable {A t C d : ℤ}

private theorem lagrange (n : ℤ) (hn : 0 ≤ n) : ∃ x : Vec ℤ, q x = n := by
  obtain ⟨a,b,c,e,h⟩ := Nat.sum_four_squares n.toNat
  refine ⟨![(a : ℤ),b,c,e], ?_⟩
  have eq : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 + (e : ℤ)^2 = n := by
    rw [← Int.toNat_of_nonneg hn]
    exact_mod_cast h
  simpa [q, Fin.sum_univ_four] using eq

private theorem target_residue (cop : IsCoprime A t)
    (disc : d = A*C - t^2) {s n : ℤ} (hs : s ≡ 1 [ZMOD A])
    {x : Vec ℤ} (hx : q x = A*n - d*s^2) :
    ∃ r : Vec ℤ, q r ≡ 1 [ZMOD A] ∧ ∀ i, t * r i ≡ x i [ZMOD A] := by
  obtain ⟨u,v,h⟩ := cop
  have vt : v*t ≡ 1 [ZMOD A] := Int.modEq_iff_dvd.mpr ⟨u, by linear_combination -h⟩
  have qt : q x ≡ t^2 [ZMOD A] := by
    rw [hx]
    have aux := (hs.pow 2).mul_left d
    calc
      _ ≡ A*n - d*1^2 [ZMOD A] := (Int.ModEq.refl _).sub aux
      _ ≡ t^2 [ZMOD A] := Int.modEq_iff_dvd.mpr ⟨C-n, by rw [disc]; ring⟩
  refine ⟨fun i => v*x i, ?_, ?_⟩
  · rw [scale_q]
    apply (qt.mul_left (v^2)).trans
    rw [← mul_pow]
    simpa using vt.pow 2
  · intro i
    change t*(v*x i) ≡ x i [ZMOD A]
    rw [← mul_assoc, mul_comm t v]
    simpa using vt.mul_right (x i)

private theorem realise (ha : 0 < A) (hd : 0 < d) (disc : d = A*C - t^2)
    {x y : Vec ℤ} (hy : ∀ i, y i ≠ 0) (con : ∀ i, t*y i ≡ x i [ZMOD A])
    (i : Fin 4) : ∃ v ∈ values A (2*t) C, A * (v : ℤ) = valNum d x y i := by
  obtain ⟨w, hw⟩ := (con i).dvd
  have he : x i = A*w + t*y i := by omega
  have id : A * value A (2*t) C w (y i) = valNum d x y i := by
    unfold value valNum
    rw [disc, he]
    ring
  have pos : 0 < value A (2*t) C w (y i) := by
    apply (mul_pos_iff_of_pos_left ha).mp
    rw [id]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero (hy i)))
  refine ⟨(value A (2*t) C w (y i)).toNat, ⟨by omega,w,y i,?_⟩, ?_⟩
  · exact (Int.toNat_of_nonneg pos.le).symm
  · rwa [Int.toNat_of_nonneg pos.le]

private theorem transfer (ha : 0 < A) (hd : 0 < d) (disc : d = A*C - t^2)
    {x y : Vec ℤ} (hy : ∀ i, y i ≠ 0) (con : ∀ i, t*y i ≡ x i [ZMOD A])
    (inj : Function.Injective (valNum d x y)) {n : ℕ} (tot : q x + d*q y = A*n) :
    ∃ B : Finset ℕ, (∀ z ∈ B, z ∈ values A (2*t) C) ∧ B.card = 4 ∧ ∑ z ∈ B, z = n := by
  choose v hv eq using realise ha hd disc hy con
  have vi : Function.Injective v := by
    intro i j h
    apply inj
    rw [← eq, ← eq, h]
  refine ⟨Finset.univ.image v, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hv i
  · simp [Finset.card_image_of_injective _ vi]
  · rw [Finset.sum_image vi.injOn]
    apply Int.natCast_inj.mp
    apply mul_left_cancel₀ ha.ne'
    rw [Nat.cast_sum, Finset.mul_sum]
    simp only [eq, valNum, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact tot

/-- In fact one gets exactly four distinct positive values, with one
    fixed choice of the squared length of the second block. -/
theorem chart_exact_four (ha : 0 < A) (hd : 0 < d) (disc : d = A*C - t^2)
    (odd : IsCoprime A 2) (cop : IsCoprime A t) :
    ∀ᶠ n : ℕ in atTop, ∃ B : Finset ℕ, (∀ z ∈ B, z ∈ values A (2*t) C) ∧
      B.card = 4 ∧ ∑ z ∈ B, z = n := by
  obtain ⟨s,hs,supply⟩ := separate ha odd hd
  refine eventually_atTop.mpr ⟨(d*s^2).toNat, ?_⟩
  intro n hn
  have large : 0 ≤ A*(n : ℤ) - d*s^2 := by
    have le : d*s^2 ≤ (n : ℤ) := by omega
    nlinarith [show (1 : ℤ) ≤ A by omega, Int.natCast_nonneg n]
  obtain ⟨x, hx⟩ := lagrange _ large
  obtain ⟨r, hr, c⟩ := target_residue cop disc hs hx
  obtain ⟨y, hy, yr, pos, inj⟩ := supply x r hr
  apply transfer ha hd disc pos (fun i => ((yr i).mul_left t).trans (c i)) inj
  rw [hx, hy, sub_add_cancel]

theorem exact_four {a b c : ℤ} (pos : Positive a b c) (pr : Primitive a b c)
    (hd : 32 ∣ 4*a*c-b^2) :
    ∀ᶠ n : ℕ in atTop, ∃ B : Finset ℕ, (∀ z ∈ B, z ∈ values a b c) ∧
      B.card = 4 ∧ ∑ z ∈ B, z = n := by
  obtain ⟨A,t,C,d,ha,h,disc,odd,cop,sub⟩ := chart_four pos pr hd
  filter_upwards [chart_exact_four ha h disc odd cop] with n hn
  obtain ⟨B,hB,hc,he⟩ := hn
  exact ⟨B,fun z hz => sub (hB z hz),hc,he⟩

private theorem ord_le_restricted (V : Set ℕ) : basisOrder V ≤ restrictedOrder V := by
  refine le_iInf fun h => le_iInf fun hr => ?_
  have ho : HasOrder V h := by
    filter_upwards [hr] with n hn
    obtain ⟨s,hs,hc,he⟩ := hn
    exact ⟨s.val,hs,hc,(Finset.sum_val s).trans he⟩
  exact iInf_le_of_le h (iInf_le_of_le ho le_rfl)

theorem orders_four {a b c : ℤ} (pos : Positive a b c) (pr : Primitive a b c)
    (hd : 32 ∣ 4*a*c-b^2) :
    (basisOrder (values a b c), restrictedOrder (values a b c)) = (4,4) := by
  have hr : HasRestrictedOrder (values a b c) 4 := by
    filter_upwards [exact_four pos pr hd] with n hn
    obtain ⟨s,hs,hc,he⟩ := hn
    exact ⟨s,hs,hc.le,he⟩
  have up : restrictedOrder (values a b c) ≤ 4 :=
    iInf_le_of_le 4 (iInf_le_of_le hr (by decide))
  have lo := lower_four pos pr hd
  have mid := ord_le_restricted (values a b c)
  exact Prod.ext (le_antisymm (mid.trans up) lo) (le_antisymm up (lo.trans mid))

private theorem no_small {a b c : ℤ} (hd : 32 ∣ 4*a*c-b^2) :
    (a,b,c) ∉ seven ∧ (a,b,c) ∉ three := by
  constructor
  · intro h
    simp only [seven, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> norm_num at hd
  · intro h
    simp only [three, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> norm_num at hd

/-- This proves the literal 32-divisible branch of BinaryPrefix.Classification. -/
theorem classification_four (a b c : ℤ) (r : Reduced a b c) (pr : Primitive a b c)
    (hd : 32 ∣ 4*a*c-b^2) :
    (basisOrder (values a b c), restrictedOrder (values a b c)) = table a b c := by
  have pos : Positive a b c := by
    obtain ⟨ha,hb,hba,hac⟩ := r
    exact ⟨ha, by nlinarith⟩
  have sm := no_small hd
  rw [table, ite_eq_right sm.1, ite_eq_right sm.2, ite_eq_left hd]
  exact orders_four pos pr hd

/-- The arithmetic hypothesis still needed to use the full prefix test. -/
def RemainingClassification : Prop :=
  ∀ a b c : ℤ, Reduced a b c → Primitive a b c → ¬32 ∣ 4*a*c-b^2 →
    (basisOrder (values a b c), restrictedOrder (values a b c)) = table a b c

theorem classification_iff_remaining : Classification ↔ RemainingClassification := by
  refine ⟨fun h a b c r p _ => h a b c r p, ?_⟩
  intro h a b c r p
  by_cases hd : 32 ∣ 4*a*c-b^2
  · exact classification_four a b c r p hd
  · exact h a b c r p hd

theorem prefix_remaining (H : RemainingClassification) {V : Set ℕ} (f : Family V) :
    basisOrder V ≠ restrictedOrder V ↔ initial V 11 ∈ rows :=
  prefix_iff (classification_iff_remaining.mpr H) f

end Erdos338.Binary
