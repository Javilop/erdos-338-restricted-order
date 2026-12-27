import BinaryPrefix

/-! Representation by the orthogonal sum of two copies of a binary form. -/

namespace Erdos338.Binary
set_option autoImplicit false

def RepresentsTwo (a b c n : ℤ) : Prop :=
  ∃ x y z w : ℤ, value a b c x y + value a b c z w = n

end Erdos338.Binary
