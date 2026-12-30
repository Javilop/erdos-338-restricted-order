import ShiftWidth

/-! Count pair sums along a single translate of the first column. -/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical
noncomputable section

def neighbours (U Q : ℕ → Prop) (j : ℕ) : Finset ℕ :=
  (range j).filter fun i => U (pp i 0) ∧ pairs Q (pp i 0 + pp j 0)

def Light (U Q : ℕ → Prop) (r : ℕ) : Prop :=
  ∀ M, ∃ j, M ≤ j ∧ U (pp j 0) ∧ (neighbours U Q j).card ≤ r

def Clear (g : Network) : Prop :=
  ∀ M, ∃ j, M ≤ j ∧ ∀ i, i < j → ¬ Touch g i j

end
end Erdos338.Four.Pair.Shift
