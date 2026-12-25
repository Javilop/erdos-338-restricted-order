import StencilCore

/-! Diagonal exchanges and one path of cumulative exchanges suffice. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

variable {k i : ℕ} {G C : Finset (Finset ℕ)} {A E J : Finset ℕ}
    {x t g : ℕ → ℕ} {φ : Finset ℕ → Finset ℕ}

/-- A loss on one diagonal survives all other diagonals, but does not
survive the cumulative exchange. -/
def Separate (E : Finset ℕ) (g : ℕ → ℕ) (A : Finset ℕ) (φ : Finset ℕ → Finset ℕ) : Prop :=
  ∀ i ∈ A, ∀ u ∈ φ E, u ∉ φ (replaceAt E i (g i)) →
    u ∉ φ (slide E g A) ∧ ∀ j ∈ A, i ≠ j → u ∈ φ (replaceAt E j (g j))

theorem Separate.step (old : Separate E g A φ)
    (eq : (φ E).val + (φ (slide E g (insert i A))).val =
      (φ (slide E g A)).val + (φ (replaceAt E i (g i))).val) :
    Separate E g (insert i A) φ := by
  intro j r u h l
  rcases mem_insert.mp r with rfl|a
  · rw [add_comm (φ (slide E g A)).val] at eq
    obtain ⟨keep,out⟩ := corner eq h l
    refine ⟨out,?_⟩
    intro w b ne
    have q := (mem_insert.mp b).resolve_left ne.symm
    by_contra v
    exact (old w q u h v).1 keep
  obtain ⟨lost,other⟩ := old j a u h l
  obtain ⟨keep,out⟩ := corner eq h lost
  refine ⟨out,?_⟩
  intro w b ne
  rcases mem_insert.mp b with rfl|r
  · exact keep
  exact other w r ne

theorem path_card
    (size : C.card ≤ max 1 (2 * A.card)) (n : i ∉ A) :
    (insert (slide E g (insert i A)) (insert (replaceAt E i (g i)) C)).card ≤
      max 1 (2 * (insert i A).card) := by
  rw [card_insert_of_notMem n]
  by_cases e : A = ∅
  · subst A
    have eq : slide E g {i} = replaceAt E i (g i) := by
      ext w
      simp [slide,replaceAt,and_comm]
    rw [show insert i (∅ : Finset ℕ) = {i} from rfl,eq,insert_idem]
    rw [card_empty] at size ⊢
    have := card_insert_le (replaceAt E i (g i)) C
    omega
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have := card_insert_le (replaceAt E i (g i)) C
  have := card_insert_le (slide E g (insert i A)) (insert (replaceAt E i (g i)) C)
  omega

/-- The diagonal and the path use at most two tests per position.
At the first step, the diagonal and cumulative sets coincide. -/
theorem diagonal_path (e : E ∈ J.powersetCard k)
    (inj : Set.InjOn g E) (out : ∀ i ∈ E, g i ∈ J \ E) (sub : A ⊆ E) :
    ∃ C ⊆ J.powersetCard k, E ∈ C ∧ slide E g A ∈ C ∧
      (∀ i ∈ A, replaceAt E i (g i) ∈ C) ∧ C.card ≤ max 1 (2 * A.card) ∧
      ∀ ⦃x t φ⦄, Patch C k x t φ → Separate E g A φ := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨{E},singleton_subset_iff.mpr e,mem_singleton_self _,by simp [slide],by simp,
      by simp,?_⟩
    intro x t φ _
    simp [Separate]
  | @insert i A n ih =>
    obtain ⟨p,s⟩ := insert_subset_iff.mp sub
    obtain ⟨C,c,a,b,d,v,old⟩ := ih s
    obtain ⟨r,q,step⟩ := slide_step inj out s p n
    let V := slide E g (insert i A)
    let L := replaceAt E i (g i)
    let W := insert V (insert L C)
    have m : V ∈ J.powersetCard k := by
      unfold V
      rw [step]
      exact replaceAt_mem (c b) r q
    refine ⟨W,insert_subset m (insert_subset (replaceAt_mem e p (out i p)) c),
      mem_insert_of_mem (mem_insert_of_mem a),mem_insert_self _ _,?_,path_card v n,?_⟩
    · intro j h
      rcases mem_insert.mp h with rfl|u
      · exact mem_insert_of_mem (mem_insert_self _ _)
      exact mem_insert_of_mem (mem_insert_of_mem (d j u))
    intro x t φ R
    have incl : C ⊆ W := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    refine (old (R.restrict incl)).step (R.transport (incl a) (mem_insert_self _ _)
      (incl b) (mem_insert_of_mem (mem_insert_self _ _)) ?_)
    rw [step]
    have := replaceAt_sum t p (mem_sdiff.mp (out i p)).2
    have := replaceAt_sum t r (mem_sdiff.mp q).2
    omega

end Erdos338.Overlap.Stencil
