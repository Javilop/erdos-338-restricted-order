import Four
import Mathlib.Data.Finset.Sort

/-!
A run of local correlations on pair sums. The parameter k is the length,
not the largest value used. Every link reaches only two places ahead.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
open scoped Classical
noncomputable section

def Run (D : ℕ → Prop) (k : ℕ) : Prop :=
  ∃ (w d : ℕ) (u : ℕ → ℕ), D w ∧ 0 < d ∧
    (∀ i < k, D (u i) ∧ D (u i + d)) ∧
    (∀ i j, i < j → j < k → 2 * u i < u j) ∧
    (∀ i j, i < j → j < k → j ≤ i + 2 → ∃ z, D z ∧ z + w = u i + u j + d)

def NoAP (D : ℕ → Prop) : Prop :=
  ∀ a b c, D a → D b → D c → a + c = 2 * b → a = c

def Cert (A : Set ℕ) (h N : ℕ) (D : ℕ → Prop) : Prop :=
  ∀ a b, a ≠ b → ¬ D (a+b) →
    N + a ∈ resSumset A h ∨ N + b ∈ resSumset A h

end
end Erdos338.Four.Pair
