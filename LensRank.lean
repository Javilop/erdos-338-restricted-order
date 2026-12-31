import LensMarks
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

/-! Each finite section is a binary partial matrix with a prescribed diagonal
and some prescribed zeros above it. Coordinates outside P impose no conditions.
The lower bound comes from a triangular minor. Colouring is one possible way
to build a completion for the reverse implication. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
open Matrix
variable {P Q H : ℕ → Prop} {N r : ℕ}

def sectionBound (P Q H : ℕ → Prop) (N r : ℕ) : Prop :=
  ∃ M : Matrix (Fin (N+1)) (Fin (N+1)) (ZMod 2), M.rank ≤ r ∧
    (∀ i, P i.val → M i i = 1) ∧ (∀ i j, mark P Q H i.val j.val → M i j = 0)

def bound (P Q H : ℕ → Prop) (r : ℕ) := ∀ N, sectionBound P Q H N r

/-- An arithmetic condition on the membership bits of the given set. -/
def criterion (A : Set ℕ) : Prop := ∃ r, bound (readP A) (readQ A) (readH A) r

/-- Among any r+1 addresses the zero prescription misses an upper entry. -/
theorem escape (h : sectionBound P Q H N r) (y : Fin (r+1) → ℕ)
    (hy : ∀ i, P (y i)) (small : ∀ i, y i ≤ N) :
    ∃ i j, i < j ∧ ¬mark P Q H (y i) (y j) := by
  obtain ⟨M,lo,diag,zeros⟩ := h
  by_contra! all
  let f : Fin (r+1) → Fin (N+1) := fun i => ⟨y i, Nat.lt_succ_of_le (small i)⟩
  let B := M.submatrix f f
  have tri : B.IsLowerTriangular := by
    intro i j ij
    exact zeros _ _ (all i j ij)
  have bd (i : Fin (r+1)) : B i i = 1 := diag _ (hy i)
  have unit : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_of_isLowerTriangular B tri]
    simp [bd]
  have low : B.rank ≤ r := (Matrix.rank_submatrix_le M f f).trans lo
  rw [Matrix.rank_of_isUnit B unit,Fintype.card_fin] at low
  omega

theorem of_colouring {α : Type} [Fintype α] [DecidableEq α] (c : ℕ → α)
    (ok : ∀ y t, mark P Q H y t → c y ≠ c t) : bound P Q H (Fintype.card α) := by
  intro N
  let f : Fin (N+1) → α := fun i => c i.val
  let I : Matrix α α (ZMod 2) := 1
  refine ⟨I.submatrix f f, (Matrix.rank_submatrix_le I f f).trans I.rank_le_card_width,?_,?_⟩
  · intro i _
    simp [I]
  · intro i j hij
    exact Matrix.one_apply_ne (ok i.val j.val hij)

end Erdos338.Four.Lens
