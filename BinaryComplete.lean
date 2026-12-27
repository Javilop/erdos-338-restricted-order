import BinaryResidual
import BinaryPrimitive
import BinaryTenA
import BinaryTenB
import BinaryProbes
import BinaryDepth
import BinaryQueriesCount

/-!
The binary classification and the sharp tests on the value set, without
an arithmetic table as a premise. The input to the tests is membership in
a set promised to be in Family. No coefficients or orders are supplied.
-/
namespace Erdos338.Binary
open Filter
set_option autoImplicit false

theorem odd_ten (n : ℕ) (large : 43 < n) (odd : Odd n) :
    RepresentsTwo 1 0 10 n ∧ RepresentsTwo 2 0 5 n := by
  obtain ⟨a,b,c,d,eq,par,prim⟩ := Sphere.odd_primitive_four n odd
  exact ⟨ten_A (by omega) eq par prim, ten_B (by omega) eq par prim⟩

theorem odd_covers : OddCovers := by
  filter_upwards [eventually_gt_atTop (43 : ℕ)] with n large
  exact odd_ten n large

/-- All four rows of the arithmetic table, for all reduced primitive forms. -/
theorem classification : Classification :=
  classification_iff_odd.mpr odd_covers

open scoped Classical in
/-- Both orders from observations on the set alone. -/
theorem orders_from_set {V : Set ℕ} (f : Family V) :
    (basisOrder V, restrictedOrder V) =
      if initial V 11 ∈ rows then (2,3) else
      if 1 ∈ V ∧ 2 ∈ V then (2,2) else
      if TestFour V then (4,4) else (3,3) := by
  obtain ⟨a,b,c,r,p,rfl⟩ := reduced_rep f
  have pos : Positive a b c := by
    obtain ⟨ha,hb,hba,hac⟩ := r
    exact ⟨ha, by nlinarith⟩
  simp only [classification a b c r p, table, recognize r, recognize_two r,
    testFour_iff_disc pos p]

theorem prefix_unconditional {V : Set ℕ} (f : Family V) :
    basisOrder V ≠ restrictedOrder V ↔ initial V 11 ∈ rows :=
  prefix_iff classification f

theorem equality_unconditional {V : Set ℕ} (f : Family V) :
    basisOrder V = restrictedOrder V ↔ initial V 11 ∉ rows := by
  rw [← prefix_unconditional f, not_ne_iff]

theorem exceptional_unconditional {V : Set ℕ} (f : Family V) (test : initial V 11 ∈ rows) :
    basisOrder V = 2 ∧ restrictedOrder V = 3 :=
  exceptional_orders classification f test

theorem sharp_orders :
    (basisOrder (values 1 0 10), restrictedOrder (values 1 0 10)) = (2,3) ∧
    (basisOrder (values 1 1 10), restrictedOrder (values 1 1 10)) = (3,3) :=
  witness_orders classification

theorem sharp_prefix (m : ℕ) (u : m < 11) :
    ¬ ∃ P : List ℕ → Prop, ∀ V : Set ℕ, Family V →
      (basisOrder V ≠ restrictedOrder V ↔ P (initial V m)) :=
  no_shorter classification m u

theorem smaller_unconditional {V : Set ℕ} (f : Family V) :
    (basisOrder V ≠ restrictedOrder V ↔ Eight V) ∧
    (basisOrder V ≠ restrictedOrder V ↔ Five V) :=
  smaller_tests classification f

theorem sharp_fixed (k : ℕ) :
    (∃ q : List ℕ, q.length ≤ k ∧ (∀ i ∈ q, 1 ≤ i ∧ i ≤ 11) ∧
      ∃ P : List Bool → Prop, ∀ V : Set ℕ, Family V →
        (basisOrder V ≠ restrictedOrder V ↔ P (replies q V))) ↔ 8 ≤ k :=
  fixed_minimum classification k

open scoped Classical in
theorem sharp_adaptive :
    ¬ ∃ Q : QueryTree 4, ∀ V : Set ℕ, Family V →
      (basisOrder V ≠ restrictedOrder V ↔ Q.run (fun n => decide (n ∈ V)) = true) :=
  no_four classification

end Erdos338.Binary
