import ShiftStrategy
import ShiftFinite
import ShiftLocal
import ShiftSharp
import ShiftBands

/-! No continuous choice of a number of failures or of an upper
end point from the pair data and finitely many membership bits.
The positive proof is independent of every result in this file. -/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {g : Network} {N b K : ℕ} {Z : ℕ → Prop}

/-- At any fixed positive choice of cells the pair data leave arbitrarily
many simultaneous late failures, even after a finite membership search.
A cutoff, a count bound or the largest endpoint of a finite cover all
fail under the same argument. -/
theorem beyond (hb : 0 < b) (bb : b < 17) (clear : Clear g)
    (tail : ∀ i ≥ K, ¬Z i) (bound : Set ℕ → ℕ)
    (finite : ∃ M, ∀ Q, Layout g N b Z Q →
      (∀ m ≤ M, m ∈ family N Q ↔ m ∈ family N (hub g N b Z)) →
      bound (family N Q) = bound (family N (hub g N b Z))) :
    ∃ Q, Layout g N b Z Q ∧
      readP (family N Q) = source N ∧ pairs (readQ (family N Q)) = pairs (hub g N b Z) ∧
      restrictedOrder (family N Q) = 3 ∧ rate (family N Q) K ∧
      ∃ x : Fin (bound (family N Q)+1) → ℕ, StrictMono x ∧
        ∀ i, bound (family N Q) < x i ∧ collision (family N Q) 3 (x i) ∧
          x i ∉ resSumset (family N Q) 3 := by
  obtain ⟨M,stable⟩ := finite
  let c := bound (family N (hub g N b Z))
  obtain ⟨i,P,_,_,_,_,inc,high,_,all⟩ :=
    Ambiguity.masks g N hb bb Z ⟨K,tail⟩ (c+1) (M+c)
  let F := fun _ : Fin (c+1) => True
  obtain ⟨hq,same,pref,bits,_⟩ := all F
  have eq := stable (P F) hq (fun m le => pref m (by omega))
  have small := sparse hq clear tail
  refine ⟨P F,hq,(columns hq.pos).1,same,positive hq small,small,?_⟩
  rw [eq]
  refine ⟨fun j => line (pp i j.val),inc,?_⟩
  intro j
  exact ⟨(Nat.le_add_left _ _).trans_lt (high j).2.2,(bits j).1,(bits j).2.mpr trivial⟩

/-- At every prescribed finite scale the very same local game can
succeed in the other order. -/
theorem other_order (clear : Clear g) (N : ℕ) {b : ℕ}
    (hb : 0 < b) (bb : b < 17) (M : ℕ) :
    ∃ t ≥ N+M, ∃ Z Q, Layout g N b Z Q ∧
      (neighbours (source N) Q t).card = 0 ∧
      restrictedOrder (family N Q) = 4 ∧
      (∀ n ≤ M, n ∈ family N Q ↔ n ∈ family N (core g N b)) ∧
      ∀ x : ℕ → ℕ, StrictMono x → (∀ i < 9, x i < line (pp t 0)) →
        tetrahedron (family N Q) 3 x 9 := by
  obtain ⟨t,late,Z,Q,hq,empty,fourth,pref⟩ := decoy clear N hb bb M
  exact ⟨t,late,Z,Q,hq,empty,fourth,pref,
    fun _ inc bound => local_game (r:=0) hq (show N ≤ t by omega) empty.le inc bound⟩

end Erdos338.Four.Pair.Shift
