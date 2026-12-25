import Periods
import ClassicalSquares

/-! No nonconstant multiplier can preserve the square space in four slots.
    The same obstruction applies throughout the positive 2-adic square classes,
    even to non-bases, provided the occupied square residues have enough lifts. -/
noncomputable section
namespace Erdos338.Dilations
open Erdos338.Shadow Polynomial

theorem squareSupply {A : Set ℕ} {N : ℕ} (ht : ∀ a : ℕ, N < a → a^2 ∈ A) :
    supply squares A := by
  rintro d hd _ ⟨x, _, rfl⟩ L
  let y := x + (L+N+1)*d
  have hh : L+N+1 ≤ y := by
    have := Nat.mul_le_mul_left (L+N+1) hd
    unfold y
    omega
  have he : y ≡ x [MOD d] := by simp [Nat.ModEq, y]
  exact ⟨y^2, ht y (by omega), by nlinarith, he.pow 2⟩

theorem sq_constants {A : Set ℕ} (hi : ∀ a ∈ A, Cone a) (hs : supply squares A)
    (P : ℚ[X]) : P ∈ multipliers A 4 ↔ ∃ q : ℚ, P = C q := by
  constructor
  · intro hp
    rcases Nat.eq_zero_or_pos P.natDegree with he|hd
    · exact ⟨_, eq_C_of_natDegree_eq_zero he⟩
    have hl := full_local hs (upper (Set.Subset.refl _)) hd
    have hh := (local_test hp hd).mpr hl
    have hh' : restrictedOrder A ≤ (4 : ℕ∞) := restrictedOrder_le hh
    exact False.elim ((not_le_of_gt (high_order hi)) hh')
  · rintro ⟨q, rfl⟩
    exact (multipliers A 4).algebraMap_mem q

theorem square_algebra (P : ℚ[X]) :
    P ∈ multipliers squares 4 ↔ ∃ q : ℚ, P = C q := by
  refine sq_constants ?_ (squareSupply (A:=squares) (N:=0) (fun a ha => ⟨a,ha,rfl⟩)) _
  rintro _ ⟨x, _, rfl⟩
  exact square x

end Erdos338.Dilations
