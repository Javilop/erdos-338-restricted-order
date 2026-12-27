import BinaryRep

/-! A pair crossing between the two blocks, and parity for the second form. -/

namespace Erdos338.Binary.Five
set_option autoImplicit false

def Cross (a b c d : ℤ) : Prop :=
  5 ∣ a^2+c^2 ∨ 5 ∣ a^2+d^2 ∨ 5 ∣ b^2+c^2 ∨ 5 ∣ b^2+d^2

def Mixed (a b c d : ℤ) : Prop :=
  a%2=b%2 ∧ c%2=d%2 ∧ a%2≠c%2

end Erdos338.Binary.Five
