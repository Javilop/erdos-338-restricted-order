import PairNoise

/-!
The constant coloring and the alternating coloring give the same
vertex set, hence identical four-clique queries on all inputs. Their
pair-sum shadows disagree even on the length-one correlation test.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair.Noise
open Finset

private theorem noTwo (P Q E W : ℕ → Prop) :
    2 ∉ resSumset (basis P Q E W) 3 := by
  rintro ⟨S,sub,_,total⟩
  have small : S ⊆ ({1} : Finset ℕ) := by
    intro n hn
    have le : n ≤ ∑ j ∈ S, j := by
      rw [← add_sum_erase S (fun j : ℕ => j) hn]
      exact Nat.le_add_right _ _
    apply mem_singleton.mpr
    rcases sub n hn with e | e | e | ⟨t,_,e⟩ | ⟨b,hb,e⟩
    · exact e
    · omega
    · omega
    · omega
    · have := hb.1
      omega
  have impossible : ∀ T ∈ ({1} : Finset ℕ).powerset, (∑ n ∈ T, n) ≠ 2 := by decide
  exact impossible S (mem_powerset.mpr small) total

/-- All colorings have exactly one missing nonnegative total. -/
theorem exactVertices (c : ℕ → Bool) :
    resSumset (basis powers powers tags (slots powers c)) 3 = {n | n ≠ 2} := by
  apply Set.ext
  intro n
  change n ∈ resSumset (basis powers powers tags (slots powers c)) 3 ↔ n ≠ 2
  constructor
  · rintro ok rfl
    exact noTwo _ _ _ _ ok
  · intro ne
    have cases : n=0 ∨ n=1 ∨ 3 ≤ n := by omega
    rcases cases with rfl | rfl | hi
    · exact ⟨∅,by simp,by simp,by simp⟩
    · have mem : 1 ∈ basis powers powers tags (slots powers c) := Or.inl rfl
      exact ⟨{1},by simp [mem],by simp,by simp⟩
    · exact vertices powers_spaced c n hi

theorem constantEmpty (s : ℕ) :
    ¬ shadow powers powers tags (slots powers (fun _ => false)) s := by
  intro h
  obtain ⟨_,_,_,_,ne,_⟩ := (shadow_iff powers_spaced powers_b4 _ s).mp h
  exact ne rfl

theorem constantStop : ¬ Run (shadow powers powers tags (slots powers (fun _ => false))) 1 := by
  rintro ⟨w,_,_,hw,_⟩
  exact constantEmpty w hw

theorem phaseRun : Run (shadow powers powers tags (slots powers phase)) 1 := by
  obtain ⟨u,_,hu,hv⟩ := repeatedDifference 0
  refine ⟨u,32736,fun _ => u,hu,by decide,fun _ _ => ⟨hu,hv⟩,?_,?_⟩
  · intro i j ij small
    omega
  · intro i j ij small
    omega

/-- Even complete knowledge of the vertex set and all tetrahedron
queries does not determine the length-one test for the shadow. -/
theorem contrast :
    ∃ U W : ℕ → Prop,
      resSumset (basis powers powers tags U) 3 = resSumset (basis powers powers tags W) 3 ∧
      (∀ x m, tetrahedron (basis powers powers tags U) 3 x m ↔
        tetrahedron (basis powers powers tags W) 3 x m) ∧
      ¬ Run (shadow powers powers tags U) 1 ∧ Run (shadow powers powers tags W) 1 := by
  have same := (exactVertices (fun _ => false)).trans (exactVertices phase).symm
  refine ⟨slots powers (fun _ => false),slots powers phase,same,?_,constantStop,phaseRun⟩
  intro x m
  unfold tetrahedron
  rw [same]

end Erdos338.Four.Pair.Noise
