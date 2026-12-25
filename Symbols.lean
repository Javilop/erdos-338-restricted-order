import Dilates

/-! The dummy labels have degree zero. All other labels have positive degree
    and there is exactly one label for each positive basis element. -/
noncomputable section
namespace Erdos338.Dilations
open Finset
variable {A : Set ℕ} {h n : ℕ}

def realized (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧ ∑ a ∈ S, a = n

theorem ordered (hs : realized A h n) :
    ∃ t : Fin h → ℕ, (∀ i, t i ∈ labels A h) ∧ StrictMono t ∧ level t = n := by
  obtain ⟨S, hA, hs, hn⟩ := hs
  let U := S.erase 0
  have hc : U.card ≤ h := (Finset.card_erase_le).trans hs
  let V := U.image (h + ·)
  let W := range (h - U.card)
  have he : Set.InjOn (h + ·) (↑U : Set ℕ) :=
    fun _ _ _ _ hh => Nat.add_left_cancel hh
  have hd : Disjoint W V := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    have := mem_range.mp hx
    omega
  have hcard : (W ∪ V).card = h := by
    rw [card_union_of_disjoint hd, card_range, card_image_of_injOn he]
    omega
  let f := (W ∪ V).orderEmbOfFin hcard
  refine ⟨f, ?_, f.strictMono, ?_⟩
  · intro i
    rcases mem_union.mp ((W ∪ V).orderEmbOfFin_mem hcard i) with hi|hi
    · exact Or.inl (lt_of_lt_of_le (mem_range.mp hi) (Nat.sub_le _ _))
    · obtain ⟨a, ha, heq⟩ := mem_image.mp hi
      obtain ⟨h0, ha⟩ := mem_erase.mp ha
      change h + a = f i at heq
      rw [← heq]
      exact Or.inr ⟨by omega, by simpa using hA a ha⟩
  · have him : univ.image f = W ∪ V := image_orderEmbOfFin_univ _ _
    have hsum : ∑ x ∈ W, (x - h) = 0 := by
      exact sum_eq_zero fun x hx => Nat.sub_eq_zero_of_le <|
        le_trans (mem_range.mp hx).le (Nat.sub_le _ _)
    change ∑ i, (f i - h) = n
    have hu : ∑ x ∈ U, x = n := by
      rw [← hn]
      refine sum_subset (erase_subset _ _) ?_
      intro x hx hh
      exact Classical.byContradiction fun hx0 => hh (mem_erase.mpr ⟨hx0, hx⟩)
    rw [← sum_image (f := fun x => x - h) f.injective.injOn, him, sum_union hd,
      hsum, zero_add, sum_image he]
    simpa using hu

theorem recover {t : Fin h → ℕ} (ht : ∀ i, t i ∈ labels A h)
    (hi : Function.Injective t) : realized A h (level t) := by
  let I := univ.filter fun i => h < t i
  let f := fun i => t i - h
  have inj : Set.InjOn f (↑I : Set (Fin h)) := by
    intro i hi' j hj' he
    have h1 := (mem_filter.mp hi').2
    have h2 := (mem_filter.mp hj').2
    apply hi
    unfold f at he
    omega
  refine ⟨I.image f, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi', rfl⟩ := mem_image.mp ha
    have h1 := (mem_filter.mp hi').2
    exact ((ht i).resolve_left (not_lt_of_ge h1.le)).2
  · rw [card_image_of_injOn inj]
    exact (card_le_univ I).trans (by simp)
  · rw [sum_image inj]
    exact sum_subset (filter_subset _ _) fun i hi' he =>
      Nat.sub_eq_zero_of_le (le_of_not_gt fun hlt => he (mem_filter.mpr ⟨hi',hlt⟩))

end Erdos338.Dilations
