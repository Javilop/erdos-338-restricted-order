import LensMove

/-! Four moves on an arbitrary challenge. The only difference between the
prefix statement and the global one is the choice of finite section. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
open Finset
variable {A : Set ℕ} {P Q H : ℕ → Prop} {m r N h : ℕ} {x : ℕ → ℕ} {I : Finset ℕ}

private theorem collect (sup : Supply A P Q H) (even : allEven P) (ok : safe P)
    (rank : sectionBound P Q H N r) (inc : StrictMono x)
    (hits : ∀ i < m, collision A 3 (x i)) (cap : ∀ i < m, x i ≤ row N) (d : ℕ)
    (eligible : ∀ i ∈ I, i < m) (sz : 2*r+1+d ≤ I.card) :
    tetrahedron A 3 x m ∨ ∃ U : Finset ℕ, U ⊆ I ∧ U.card = d ∧
      ∀ i ∈ U, x i ∈ resSumset A 3 := by
  induction d generalizing I with
  | zero => exact Or.inr ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ d ih =>
    obtain ⟨t,tI,eq⟩ := exists_subset_card_eq (show 2*r+2 ≤ I.card by omega)
    let f := t.orderEmbOfFin eq
    have mem (j : Fin (2*r+2)) : f j ∈ I := tI (t.orderEmbOfFin_mem eq j)
    rcases move sup even ok rank inc hits cap f f.strictMono (fun j => eligible _ (mem j)) with hit | ⟨j,vi⟩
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

/-- A single low-rank section gives a four-vertex decision up to that address. -/
theorem prefix_game (sup : Supply A P Q H) (even : allEven P) (ok : safe P)
    (rank : sectionBound P Q H N r) (inc : StrictMono x)
    (hits : ∀ i < 2*r+5, collision A 3 (x i))
    (cap : ∀ i < 2*r+5, x i ≤ row N) : tetrahedron A 3 x (2*r+5) := by
  have eligible (i : ℕ) (hi : i ∈ range (2*r+5)) := mem_range.mp hi
  rcases collect sup even ok rank inc hits cap 4 eligible (by simp) with hit | ⟨F,sub,eq,good⟩
  · exact hit
  exact direct inc (U:=F) (fun i hi => ⟨eligible i (sub hi),good i hi⟩) eq.ge

theorem all_game (sup : Supply A P Q H) (even : allEven P) (ok : safe P)
    (rank : bound P Q H r) (inc : StrictMono x)
    (hits : ∀ i < 2*r+5, collision A 3 (x i)) : tetrahedron A 3 x (2*r+5) := by
  apply prefix_game sup even ok (rank (x (2*r+5))) inc hits
  intro i hi
  have := inc hi
  unfold row
  omega

end Erdos338.Four.Lens
