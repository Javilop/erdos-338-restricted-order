import BinaryPrefix
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.IntervalCases

/-!
Order two for binary forms with universal orthogonal square and values
closed under doubling. This treats [1,0,1] and [1,0,2] unconditionally.
For [1,1,2] only the universality lemma is left to the next module.
-/

namespace Erdos338.Binary
set_option autoImplicit false

def DoubleUniversal (b c : ℤ) : Prop :=
  ∀ n : ℕ, ∃ x y z w : ℤ, value 1 b c x y + value 1 b c z w = (n : ℤ)

def DoubleClosed (b c : ℤ) : Prop :=
  ∀ x y : ℤ, ∃ z w : ℤ, value 1 b c z w = 2 * value 1 b c x y

private theorem value_nonneg {b c : ℤ} (hr : Reduced 1 b c) (x y : ℤ) :
    0 ≤ value 1 b c x y := by
  have hc : 0 ≤ c := le_trans (by decide : (0 : ℤ) ≤ 1) hr.2.2.2
  have h := box_bound hr x y
  have h₀ := mul_nonneg hc (sq_nonneg y)
  have h₁ := sq_nonneg x
  linarith

private theorem one_value {b c x y : ℤ} {n : ℕ}
    (he : value 1 b c x y = (n : ℤ)) : n ∈ resSumset (values 1 b c) 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp⟩
  refine ⟨{n}, ?_, by simp, by simp⟩
  intro t ht
  rw [Finset.mem_singleton.mp ht]
  exact ⟨hn,x,y,he⟩

/-- Remove zeros. Two equal positive values are replaced by a single value. -/
theorem double_cover {b c : ℤ} (hr : Reduced 1 b c)
    (hu : DoubleUniversal b c) (hd : DoubleClosed b c) (n : ℕ) :
    n ∈ resSumset (values 1 b c) 2 := by
  obtain ⟨x,y,z,w,he⟩ := hu n
  let a := (value 1 b c x y).toNat
  let d := (value 1 b c z w).toNat
  have ha : value 1 b c x y = (a : ℤ) := (Int.toNat_of_nonneg (value_nonneg hr x y)).symm
  have hd' : value 1 b c z w = (d : ℤ) := (Int.toNat_of_nonneg (value_nonneg hr z w)).symm
  rw [ha,hd'] at he
  rcases Nat.eq_zero_or_pos a with az | ap
  · exact one_value (x := z) (y := w) (by omega)
  rcases Nat.eq_zero_or_pos d with dz | dp
  · exact one_value (x := x) (y := y) (by omega)
  by_cases had : a = d
  · obtain ⟨u,v,hv⟩ := hd x y
    exact one_value (x := u) (y := v) (by omega)
  refine ⟨{a,d}, ?_, Finset.card_le_two, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨ap,x,y,ha⟩
    · exact ⟨dp,z,w,hd'⟩
  · rw [Finset.sum_pair had]
    omega

theorem double_orders {b c : ℤ} (hr : Reduced 1 b c)
    (hu : DoubleUniversal b c) (hd : DoubleClosed b c)
    (hm : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ∉ values 1 b c) :
    (basisOrder (values 1 b c), restrictedOrder (values 1 b c)) = (2,2) := by
  let A := values 1 b c
  have lower : (2 : ℕ∞) ≤ basisOrder A := by
    refine le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr ?_
    by_contra! h
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ht
    obtain ⟨n,hn,ne⟩ := hm (N+1)
    obtain ⟨s,hs,hc,he⟩ := hN n (by omega)
    have hcard : s.card = 1 := by
      by_contra h'
      have hzero := Multiset.card_eq_zero.mp (show s.card = 0 by omega)
      simp [hzero] at he
      omega
    obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp hcard
    simp only [Multiset.sum_singleton] at he
    exact ne (hs n (by simp [he]))
  have comp : basisOrder A ≤ restrictedOrder A := by
    refine le_iInf fun k => le_iInf fun h => ?_
    have ho : HasOrder A k := by
      refine Filter.Eventually.mono h ?_
      rintro n ⟨s,hs,hc,he⟩
      exact ⟨s.val, fun t ht => hs t ht, hc, (Finset.sum_val _).trans he⟩
    exact iInf_le_of_le k (iInf_le_of_le ho le_rfl)
  have upper : restrictedOrder A ≤ 2 := by
    have h : HasRestrictedOrder A 2 :=
      Filter.Eventually.of_forall (double_cover hr hu hd)
    exact iInf_le_of_le 2 (iInf_le_of_le h le_rfl)
  exact Prod.ext (le_antisymm (comp.trans upper) lower) (le_antisymm upper (lower.trans comp))

private theorem square_mod_seven (x : ℤ) : x^2 % 7 ≠ 5 := by
  rw [pow_two,Int.mul_emod]
  have lo : 0 ≤ x % 7 := by omega
  have hi : x % 7 < 7 := by omega
  interval_cases x % 7 <;> decide

theorem closed112 : DoubleClosed 1 2 := by
  intro x y
  exact ⟨-2*y,x+y,by unfold value; ring⟩

theorem gaps112 (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ n ∉ values 1 1 2 := by
  refine ⟨7*N+3,by omega,?_⟩
  rintro ⟨_,x,y,h⟩
  have he : (2*x+y)^2 + 7*y^2 = 4 * value 1 1 2 x y := by unfold value; ring
  rw [h] at he
  exact square_mod_seven (2*x+y) (by omega)

theorem orders112_of_universal (hu : DoubleUniversal 1 2) :
    (basisOrder (values 1 1 2), restrictedOrder (values 1 1 2)) = (2,2) :=
  double_orders (by unfold Reduced; decide) hu closed112 gaps112

private theorem lagrange_int (n : ℕ) :
    ∃ a b c d : ℤ, a^2 + b^2 + c^2 + d^2 = (n : ℤ) := by
  obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares n
  exact ⟨a,b,c,d,by exact_mod_cast he⟩

private theorem square_mod_eight (x : ℤ) :
    x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  rw [pow_two,Int.mul_emod]
  have lo : 0 ≤ x % 8 := by omega
  have hi : x % 8 < 8 := by omega
  interval_cases x % 8 <;> decide

theorem universal101 : DoubleUniversal 0 1 := by
  intro n
  obtain ⟨a,b,c,d,he⟩ := lagrange_int n
  refine ⟨a,b,c,d,?_⟩
  rw [← he]
  unfold value
  ring

theorem closed101 : DoubleClosed 0 1 := by
  intro x y
  exact ⟨x+y,x-y,by unfold value; ring⟩

theorem gaps101 (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ n ∉ values 1 0 1 := by
  refine ⟨4*N+3,by omega,?_⟩
  rintro ⟨_,x,y,h⟩
  simp only [value,zero_mul,one_mul,add_zero] at h
  have hx := square_mod_eight x
  have hy := square_mod_eight y
  omega

theorem orders101 :
    (basisOrder (values 1 0 1), restrictedOrder (values 1 0 1)) = (2,2) :=
  double_orders (by unfold Reduced; decide) universal101 closed101 gaps101

/-- Rotate a pair of Lagrange coordinates of equal parity. -/
private theorem pair_halves (x y : ℤ) (hp : x % 2 = y % 2) :
    ∃ a b : ℤ, x^2 + y^2 = 2*a^2 + 2*b^2 := by
  let a := (x+y)/2
  let b := (x-y)/2
  have hx : a+b = x := by unfold a b; omega
  have hy : a-b = y := by unfold a b; omega
  refine ⟨a,b,?_⟩
  calc
    x^2+y^2 = (a+b)^2+(a-b)^2 := by rw [hx,hy]
    _ = _ := by ring

theorem universal102 : DoubleUniversal 0 2 := by
  intro n
  obtain ⟨a,b,c,d,he⟩ := lagrange_int n
  have h : a % 2 = b % 2 ∨ a % 2 = c % 2 ∨ b % 2 = c % 2 := by omega
  rcases h with hab | hac | hbc
  · obtain ⟨s,t,hs⟩ := pair_halves a b hab
    exact ⟨c,s,d,t,by unfold value; linarith⟩
  · obtain ⟨s,t,hs⟩ := pair_halves a c hac
    exact ⟨b,s,d,t,by unfold value; linarith⟩
  · obtain ⟨s,t,hs⟩ := pair_halves b c hbc
    exact ⟨a,s,d,t,by unfold value; linarith⟩

theorem closed102 : DoubleClosed 0 2 := by
  intro x y
  exact ⟨2*y,x,by unfold value; ring⟩

theorem gaps102 (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ n ∉ values 1 0 2 := by
  refine ⟨8*N+5,by omega,?_⟩
  rintro ⟨_,x,y,h⟩
  simp only [value,zero_mul,one_mul,add_zero] at h
  have hx := square_mod_eight x
  have hy := square_mod_eight y
  omega

theorem orders102 :
    (basisOrder (values 1 0 2), restrictedOrder (values 1 0 2)) = (2,2) :=
  double_orders (by unfold Reduced; decide) universal102 closed102 gaps102

end Erdos338.Binary
