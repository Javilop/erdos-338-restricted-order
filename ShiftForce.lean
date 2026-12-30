import ShiftPlay

/-!
A finite game below a specified cell. Keep each certified vertex and remove only its
index from the pool. At no stage do we form the set of missing rows.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset

variable {N m h d t : ℕ} {Q : ℕ → Prop} {x : ℕ → ℕ} {I : Finset ℕ}
  {A : Set ℕ}

private theorem collect (hq : Offer (source N) Q d t) (inc : StrictMono x)
    (bound : ∀ i < m, x i < line (pp t 0)) (r : ℕ)
    (eligible : ∀ i ∈ I, i < m) (sz : 2*d+1+r ≤ I.card) :
    tetrahedron (family N Q) 3 x m ∨ ∃ U : Finset ℕ, U ⊆ I ∧ U.card = r ∧
      ∀ i ∈ U, x i ∈ resSumset (family N Q) 3 := by
  induction r generalizing I with
  | zero => exact Or.inr ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ r ih =>
    obtain ⟨t,tI,eq⟩ := exists_subset_card_eq (show 2*d+2 ≤ I.card by omega)
    let f := t.orderEmbOfFin eq
    have mem (j : Fin (2*d+2)) : f j ∈ I := tI (t.orderEmbOfFin_mem eq j)
    rcases play hq inc bound f f.strictMono (fun j => eligible _ (mem j)) with hit | ⟨j,vi⟩
    · exact Or.inl hit
    let i := f j
    have hi : i ∈ I := mem j
    have next (l : ℕ) (hl : l ∈ I.erase i) := eligible l (mem_erase.mp hl).2
    have left := card_erase_of_mem hi
    rcases ih next (by omega) with hit | ⟨U,sub,eq,good⟩
    · exact Or.inl hit
    have fresh : i ∉ U := fun hmem => (mem_erase.mp (sub hmem)).1 rfl
    refine Or.inr ⟨insert i U,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | belongs
      · exact hi
      · exact (mem_erase.mp (sub belongs)).2
    · rw [card_insert_of_notMem fresh,eq]
    · intro j hj
      rcases mem_insert.mp hj with rfl | belongs
      · exact vi
      · exact good j belongs

private theorem direct (inc : StrictMono x) {U : Finset ℕ}
    (hu : ∀ i ∈ U, i < m ∧ x i ∈ resSumset A h) (sz : 4 ≤ U.card) :
    tetrahedron A h x m := by
  obtain ⟨t,sub,eq⟩ := exists_subset_card_eq sz
  let f := t.orderEmbOfFin eq
  have p (i : Fin 4) := hu _ (sub (t.orderEmbOfFin_mem eq i))
  have a : f 0 < f 1 := f.strictMono (by decide)
  have b : f 1 < f 2 := f.strictMono (by decide)
  have c : f 2 < f 3 := f.strictMono (by decide)
  exact ⟨x (f 0), x (f 1), x (f 2), x (f 3), inc a, inc b, inc c,
    (p 0).2, (p 1).2, (p 2).2, (p 3).2,
    ⟨_,_,a,(p 1).1,rfl⟩, ⟨_,_,a.trans b,(p 2).1,rfl⟩, ⟨_,_,b,(p 2).1,rfl⟩,
    ⟨_,_,a.trans (b.trans c),(p 3).1,rfl⟩, ⟨_,_,b.trans c,(p 3).1,rfl⟩,
    ⟨_,_,c,(p 3).1,rfl⟩⟩

/-- A bound purely on pair data forces a clique on arbitrary inputs. -/
theorem force (hq : Offer (source N) Q d t) (inc : StrictMono x)
    (bound : ∀ i < 2*d+5, x i < line (pp t 0)) :
    tetrahedron (family N Q) 3 x (2*d+5) := by
  have eligible (i : ℕ) (hi : i ∈ range (2*d+5)) := mem_range.mp hi
  rcases collect hq inc bound 4 eligible (by simp) with hit | ⟨F,sub,eq,good⟩
  · exact hit
  exact direct inc (U:=F) (fun i hi => ⟨eligible i (sub hi),good i hi⟩) eq.ge

end Erdos338.Four.Pair.Shift
