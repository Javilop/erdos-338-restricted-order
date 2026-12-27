import Erdos338.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integral forms and the set of positive values, with multiplicities discarded. -/

namespace Erdos338.Binary
set_option autoImplicit false

def value (a b c x y : ℤ) : ℤ := a*x^2 + b*x*y + c*y^2

def values (a b c : ℤ) : Set ℕ :=
  {n | 0 < n ∧ ∃ x y : ℤ, value a b c x y = n}

def Primitive (a b c : ℤ) : Prop :=
  ∀ d : ℤ, 0 < d → d ∣ a → d ∣ b → d ∣ c → d = 1

def Positive (a b c : ℤ) : Prop := 0 < a ∧ b^2 < 4*a*c

def Reduced (a b c : ℤ) : Prop := 0 < a ∧ 0 ≤ b ∧ b ≤ a ∧ a ≤ c

end Erdos338.Binary
