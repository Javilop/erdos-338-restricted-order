import ShiftModel

/-!
All the comparisons use sums of indices in two columns of the basis.
An offer of a pair outside the second sumset concerns just one prefix.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

def Offer (U Q : ℕ → Prop) (d t : ℕ) : Prop :=
  ∀ i k : Fin (d+1) → ℕ, StrictMono i →
    (∀ s, k s ≤ i s + 1 ∧ U (pp (i s) (k s))) →
    (∀ s, i s < t) →
    ∃ a c, a < c ∧ ¬ pairs Q (pp (i a) (k a) + pp (i c) (k c))

/-- The extra three-term progression starts at a member already in the core. -/
def hub (g : Network) (N b : ℕ) (Z : ℕ → Prop) (n : ℕ) : Prop :=
  core g N b n ∨
    ∃ i k, N ≤ i ∧ k ≤ i+1 ∧ Z i ∧ (n = pp i k ∨ n = pp i k + b*offs 0)

structure Layout (g : Network) (N b : ℕ) (Z Q : ℕ → Prop) : Prop where
  positive : 0 < b
  small : b < 17
  pos : ¬Q 0
  contains : ∀ n, hub g N b Z n → Q n
  fixed : pairs Q = pairs (hub g N b Z)

end Erdos338.Four.Pair.Shift
