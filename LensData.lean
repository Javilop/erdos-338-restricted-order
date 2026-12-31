import Four
import Mathlib.Data.Finset.Sort

/-! Three independently readable columns of a positive basis with tags 1, 4 and 13. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens

def row (x : ℕ) := 600*x+2

def slot (P Q H : ℕ → Prop) (b : ℕ) : Prop :=
  0 < b ∧
  (∀ i, P i → b+1 ≠ 200*i ∧ b+5 ≠ 200*i) ∧
  (∀ i, Q i → b+4 ≠ 200*i) ∧
  (∀ i, H i → b ≠ 200*i ∧ b+1 ≠ 200*i ∧ b+2 ≠ 200*i ∧
      b+4 ≠ 200*i ∧ b+5 ≠ 200*i ∧ b+8 ≠ 200*i)

def basis (P Q H : ℕ → Prop) : Set ℕ :=
  {a | a = 1 ∨ a = 4 ∨ a = 13 ∨ ∃ b, slot P Q H b ∧ a = 3*b}

def readP (A : Set ℕ) (i : ℕ) : Prop :=
  0 < i ∧ 600*i ∈ A ∧ 600*i-3 ∉ A

def readQ (A : Set ℕ) (i : ℕ) : Prop :=
  0 < i ∧ 600*i ∈ A ∧ 600*i-12 ∉ A

def readH (A : Set ℕ) (i : ℕ) : Prop :=
  0 < i ∧ 600*i ∉ A

structure Columns (P Q H : ℕ → Prop) : Prop where
  p0 : ¬ P 0
  q0 : ¬ Q 0
  h0 : ¬ H 0
  ph : ∀ i, P i → ¬ H i
  qh : ∀ i, Q i → ¬ H i

end Erdos338.Four.Lens
