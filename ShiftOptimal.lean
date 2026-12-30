import ShiftTree
import ShiftFourBits
import ShiftSeparation

/-! Follow the path of a single input through any adaptive tree.
The entire transcript is certified by the unordered set of tested positions. -/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
variable {N m d : ℕ} {x : ℕ → ℕ} {W : (ℕ → Prop) → Prop}

theorem transcript (tree : Tree N x m d W) (B : Set ℕ) :
    ∃ S : Finset ℕ, S.card ≤ d ∧
      fixedClique N x m (fun R => W R ∧ ∀ z ∈ S, z ∈ family N R ↔ z ∈ B) := by
  induction tree with
  | leaf hit =>
    obtain ⟨a,b,c,e,ab,bc,ce,u,v,w,i,j,k,ok⟩ := hit
    exact ⟨∅,by simp,a,b,c,e,ab,bc,ce,u,v,w,i,j,k,fun R h => ok R h.1⟩
  | @split r W z _ _ yes no =>
    by_cases h : z ∈ B
    · obtain ⟨S,sz,a,b,c,e,ab,bc,ce,u,v,w,i,j,k,ok⟩ := yes
      refine ⟨insert z S,(card_insert_le _ _).trans (by omega),a,b,c,e,ab,bc,ce,u,v,w,i,j,k,?_⟩
      rintro R ⟨valid,same⟩
      exact ok R ⟨⟨valid,(same z (mem_insert_self _ _)).mpr h⟩,
        fun t ht => same t (mem_insert_of_mem ht)⟩
    · obtain ⟨S,sz,a,b,c,e,ab,bc,ce,u,v,w,i,j,k,ok⟩ := no
      refine ⟨insert z S,(card_insert_le _ _).trans (by omega),a,b,c,e,ab,bc,ce,u,v,w,i,j,k,?_⟩
      rintro R ⟨valid,same⟩
      exact ok R ⟨⟨valid,fun on' => h ((same z (mem_insert_self _ _)).mp on')⟩,
        fun t ht => same t (mem_insert_of_mem ht)⟩

theorem not_three (g : Network) (N : ℕ) {b L : ℕ} (hb : 0 < b) (bb : b < 17)
    (start : N ≤ L) (m : ℕ) :
    ¬ Tree N (Strategy.x L) m 3 (fun R => Layout g N b (fun _ => False) R) := by
  intro tree
  obtain ⟨S,sz,a,c,d,e,ac,cd,de,u,v,w,i,j,k,works⟩ :=
    transcript tree (family N (core g N b))
  exact FourBits.lower g hb bb start m S sz
    ⟨a,c,d,e,⟨ac,cd,de,u,v,w,i,j,k⟩,fun R lay _ same => works R ⟨lay,same⟩⟩

theorem optimal {g : Network} (clear : Clear g) (N : ℕ) {b : ℕ}
    (hb : 0 < b) (bb : b < 17) :
    (∀ x : ℕ → ℕ, StrictMono x →
      Tree N x 9 4 (fun R => ¬R 0 ∧ pairs R = pairs (core g N b))) ∧
    (∀ L ≥ N, ∀ m : ℕ,
      ¬Tree N (Strategy.x L) m 3 (fun R => Layout g N b (fun _ => False) R)) := by
  have lay := asLayout (minimal g N bb) hb
  exact ⟨fun _ inc => four_bits lay (sparse lay clear (K:=0) (by simp)) inc,
    fun _ start m => not_three g N hb bb start m⟩

end Erdos338.Four.Pair.Shift
