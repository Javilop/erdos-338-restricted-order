import LensMarks

/-! A residue class filler and two displaced copies of a set of indices.
The optional entries of the second column use residue zero. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens.Mask

def neat (B : ℕ → Prop) : Prop := ∀ n, B n → 64 ≤ n ∧ n % 32 = 0

def filler (n : ℕ) : Prop := n % 32 ∈ [2,3,5,17,18,23,24,26,28]

def around (B : ℕ → Prop) (n : ℕ) : Prop := B (n+1) ∨ ∃ b, B b ∧ n = b+1

def col (B S : ℕ → Prop) (n : ℕ) : Prop := filler n ∨ around B n ∨ S n

end Erdos338.Four.Lens.Mask
