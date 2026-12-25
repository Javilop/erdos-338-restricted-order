import StencilCore

/-! Short lists of groups can be encoded by complementary pairs of labels. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

variable {k i j : ℕ} {U E F : Finset ℕ} {T : Finset (Finset ℕ)}

def Separates (U : Finset ℕ) (T : Finset (Finset ℕ)) : Prop :=
  ∀ E ∈ T, ∀ F ∈ T, (∀ i ∈ U, i ∈ E ↔ i ∈ F) → E = F

/-- Adding one set creates at most one collision on a separating
coordinate set. A single additional coordinate removes that collision. -/
theorem separator (T : Finset (Finset ℕ)) :
    ∃ U : Finset ℕ, U.card ≤ T.card - 1 ∧ Separates U T := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [Separates]⟩
  | @insert E T n ih =>
    obtain ⟨U,b,s⟩ := ih
    have extend : ∃ V : Finset ℕ, U ⊆ V ∧ V.card ≤ T.card ∧
        ∀ F ∈ T, (∀ i ∈ V, i ∈ E ↔ i ∈ F) → False := by
      by_cases h : ∃ F ∈ T, ∀ i ∈ U, i ∈ E ↔ i ∈ F
      · obtain ⟨F,f,agree⟩ := h
        have ne : E ≠ F := fun d => n (d.symm ▸ f)
        obtain ⟨i,p⟩ : ∃ i, ¬ (i ∈ E ↔ i ∈ F) := by
          by_contra! h
          exact ne (Finset.ext h)
        have := card_pos.mpr (show T.Nonempty from ⟨F,f⟩)
        have := card_insert_le i U
        refine ⟨insert i U,subset_insert _ _,by omega,?_⟩
        intro G g q
        have same := s F f G g (fun j t => (agree j t).symm.trans (q j (mem_insert_of_mem t)))
        apply p
        rw [same]
        exact q i (mem_insert_self _ _)
      exact ⟨U,Subset.refl _,by omega,fun F f a => h ⟨F,f,a⟩⟩
    obtain ⟨V,u,w,d⟩ := extend
    refine ⟨V,by rw [card_insert_of_notMem n]; omega,?_⟩
    intro A a B b h
    rcases mem_insert.mp a with rfl|a'
    · rcases mem_insert.mp b with rfl|b
      · rfl
      exact (d B b h).elim
    rcases mem_insert.mp b with rfl|b
    · exact (d A a' (fun i p => (h i p).symm)).elim
    exact s A a' B b (fun i p => h i (u p))

def tag (k : ℕ) (E : Finset ℕ) (i : ℕ) := if i ∈ E then k+2*i+1 else k+2*i

def code (k : ℕ) (U E : Finset ℕ) := range (k-U.card) ∪ U.image (tag k E)

theorem tag_index (h : tag k E i = tag k F j) :
    i = j ∧ (i ∈ E ↔ j ∈ F) := by
  by_cases p : i ∈ E <;> by_cases q : j ∈ F <;> simp [tag,p,q] at h ⊢ <;> omega

theorem tag_inj (k : ℕ) (E : Finset ℕ) : Function.Injective (tag k E) :=
  fun _ _ h => (tag_index h).1

theorem tag_large (k : ℕ) (E : Finset ℕ) (i : ℕ) : k ≤ tag k E i := by
  unfold tag
  split <;> omega

theorem tag_disjoint (k : ℕ) (U E : Finset ℕ) :
    Disjoint (range (k-U.card)) (U.image (tag k E)) := by
  refine disjoint_left.mpr ?_
  intro a p q
  obtain ⟨i,_,rfl⟩ := mem_image.mp q
  have := tag_large k E i
  have := mem_range.mp p
  omega

theorem code_size (b : U.card ≤ k) (E : Finset ℕ) : (code k U E).card = k := by
  rw [code,card_union_of_disjoint (tag_disjoint _ _ _),card_range,
    card_image_of_injective _ (tag_inj _ _)]
  omega

theorem code_inj (s : Separates U T) (k : ℕ) :
    Set.InjOn (code k U) (T : Set (Finset ℕ)) := by
  intro E p F q h
  refine s E p F q ?_
  intro i r
  have a : tag k E i ∈ code k U F := h ▸ (mem_union_right _ (mem_image_of_mem _ r))
  have no : tag k E i ∉ range (k-U.card) := by
    have := tag_large k E i
    exact fun m => by have := mem_range.mp m; omega
  obtain ⟨j,_,e⟩ := mem_image.mp ((mem_union.mp a).resolve_left no)
  obtain ⟨rfl,d⟩ := tag_index e
  exact d.symm

end Erdos338.Overlap.Stencil
