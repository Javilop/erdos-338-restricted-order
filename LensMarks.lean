import LensData

/-! The two sumsets and the prescribed off-diagonal zero pattern.
Only tests on column addresses are used here. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
variable (P Q H : ℕ → Prop)

def label (x : ℕ) : Prop := x = 0 ∨ P x

def upperSum (s : ℕ) : Prop := ∃ i j, Q i ∧ Q j ∧ i ≠ j ∧ i+j = s

def doubleMix (s : ℕ) : Prop := ∃ h p, H h ∧ label P p ∧ 2*(h+p) = s

def mark (y t : ℕ) : Prop :=
  P y ∧ P t ∧ upperSum Q (y+t) ∧
  ∃ x z, label P x ∧ label P z ∧ x < y ∧ y < z ∧ z < t ∧
    (x+y+z < t ∨ doubleMix P H (x+y+z+t))

/-- The additive uniqueness hypothesis is on addresses, not on A. -/
def uniqueSix : Prop := ∀ U V : Multiset ℕ,
    U.card = 6 → V.card = 6 → (∀ u ∈ U, label P u) → (∀ v ∈ V, label P v) →
    U.sum = V.sum → U = V

def allEven : Prop := ∀ i, P i → i%2 = 0

def safe : Prop := ∀ x y z t, label P x → P y → P z → P t →
    x < y → y < z → z < t → ∀ u v, label P u → label P v →
      x+y+z+t ≠ u+u+v+v

/-- Only the reverse implication uses the constraint on long mixed sums. -/
def separated (Q : ℕ → Prop) : Prop :=
  ∃ d : ℕ, ∃ f : ℕ → Fin d, ∀ y t, P y → P t → f y = f t → 2*y < t →
    ∀ i j, Q i → Q j → i ≠ j → i+j = y+t → (i = y ∧ j = t) ∨ (i = t ∧ j = y)

end Erdos338.Four.Lens
