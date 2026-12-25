import Law
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
For each low centre only its smaller neighbours constrain its colour.
The greedy procedure needs at most h−1 colours.
-/

namespace Erdos338
open Filter
open scoped Classical

noncomputable def initial (A : Set ℕ) (n : ℕ) := (Finset.range n).filter (· ∈ A)

@[simp] theorem initial_iff {A : Set ℕ} {n a : ℕ} :
    a ∈ initial A n ↔ a < n ∧ a ∈ A := by simp [initial]

theorem low_colour (A : Set ℕ) {h : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    ∃ f : ℕ → ℕ, (∀ a, f a < h - 1) ∧
      ∀ a < n, a ∈ Low A h → ∀ x y, properPair A a x y → f a ≠ f x := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ => by change 0 < h - 1; omega, by simp⟩
  | succ n ih =>
    obtain ⟨f, hf, hc⟩ := ih
    by_cases hn : n ∈ Low A h
    · obtain ⟨_, _, t, ht, ht'⟩ := hn
      obtain ⟨c, hsmall, hmiss⟩ : ∃ c < h - 1, c ∉ t.image f := by
        by_contra! hbad
        have sub : Finset.range (h - 1) ⊆ t.image f := fun _ h => hbad _ (Finset.mem_range.mp h)
        have hle := (Finset.card_le_card sub).trans Finset.card_image_le
        rw [Finset.card_range] at hle
        omega
      refine ⟨fun a => if a = n then c else f a, fun a => ?_, ?_⟩
      · change (if a = n then c else f a) < h - 1
        split
        · exact hsmall
        · exact hf _
      intro a ha hl x y hp
      have hx := hp.2.2.1
      have hxn : x ≠ n := by omega
      by_cases he : a = n
      · subst a
        simp only [ite_true, ite_eq_right hxn]
        intro heq
        apply hmiss
        exact Finset.mem_image.mpr ⟨x, ht' x y hp, heq.symm⟩
      · simpa only [ite_eq_right he, ite_eq_right hxn] using hc a (by omega) hl x y hp
    · refine ⟨f, hf, ?_⟩
      intro a ha hl
      exact hc a (by have : a ≠ n := fun h => hn (h ▸ hl); omega) hl

theorem low_card (A : Set ℕ) {h : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    (initial (Low A h) n).card ≤ rothNumberNat n * (h - 1) := by
  obtain ⟨f, hf, hc⟩ := low_colour A hh n
  let L := initial (Low A h) n
  have hhf : ∀ a ∈ L, f a ∈ Finset.range (h - 1) := fun a _ => Finset.mem_range.mpr (hf a)
  rw [← Finset.card_range (h - 1)]
  refine Finset.card_le_mul_card_image_of_maps_to hhf _ ?_
  intro c _
  let V := L.filter (fun a => f a = c)
  have cond : ∀ a ∈ V, a < n ∧ a ∈ Low A h ∧ f a = c := by
    intro a ha
    obtain ⟨ha', he⟩ := Finset.mem_filter.mp ha
    exact ⟨(initial_iff.mp ha').1, (initial_iff.mp ha').2, he⟩
  have avoid : ∀ x ∈ V, ∀ a ∈ V, ∀ y ∈ V, x < a → x + y = a+a → False := by
    intro x hx a ha y hy hlt he
    obtain ⟨_, hlx, hfx⟩ := cond x hx
    obtain ⟨_, hly, _⟩ := cond y hy
    obtain ⟨han, hla, hfa⟩ := cond a ha
    exact hc a han hla x y
      ⟨Set.mem_insert_of_mem _ hlx.1, Set.mem_insert_of_mem _ hly.1, hlt, by omega, he⟩
      (hfa.trans hfx.symm)
  have free3 : ThreeAPFree (V : Set ℕ) := by
    intro x hx a ha y hy he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact avoid x hx a ha y hy h he
    · exact avoid y hy a ha x hx (by omega) (by omega)
  exact ThreeAPFree.le_rothNumberNat V free3 (fun a ha => (cond a ha).1) rfl

end Erdos338
