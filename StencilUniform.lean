import DenseOverlap
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Averaging a fixed test over the permutations of its ambient set. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

open Equiv

variable {J A B : Finset ℕ} {k z : ℕ}

theorem uniform {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    {X Y : Finset β} (sub : X ⊆ Y) (f : α → β) (into : ∀ a, f a ∈ Y)
    (act : ∀ b ∈ Y, ∀ c ∈ Y, ∃ g : α → α, Function.Injective g ∧
      ∀ a, f a = b → f (g a) = c) :
    (univ.filter (fun a => f a ∈ X)).card * Y.card = X.card * (univ : Finset α).card := by
  let m (b : β) := (univ.filter (fun a => f a = b)).card
  have cmp (b : β) (p : b ∈ Y) (c : β) (q : c ∈ Y) : m b ≤ m c := by
    obtain ⟨g,i,d⟩ := act b p c q
    exact card_le_card_of_injOn g (fun a h => mem_filter.mpr
      ⟨mem_univ _,d a (mem_filter.mp h).2⟩) i.injOn
  obtain ⟨a⟩ := ‹Nonempty α›
  have amount (S : Finset β) (s : S ⊆ Y) :
      (univ.filter (fun a => f a ∈ S)).card = S.card * m (f a) := by
    rw [← sum_card_fiberwise_eq_card_filter,← Nat.nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun b p => le_antisymm (cmp b (s p) _ (into a)) (cmp _ (into a) b (s p))
  have all := amount Y (Subset.refl Y)
  rw [filter_true_of_mem (fun a _ => into a)] at all
  rw [amount X sub,all]
  ac_rfl

def shift (σ : Perm ↥J) : Perm ℕ := Perm.ofSubtype σ

theorem shift_mem (σ : Perm ↥J) (p : z ∈ J) : shift σ z ∈ J := by
  rw [shift,Perm.ofSubtype_apply_of_mem σ p]
  exact (σ ⟨z,p⟩).property

theorem shift_layer (σ : Perm ↥J) (p : A ∈ J.powersetCard k) :
    A.image (shift σ) ∈ J.powersetCard k := by
  obtain ⟨s,h⟩ := mem_powersetCard.mp p
  exact mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun _ q => shift_mem σ (s q)),
    (card_image_of_injective _ (shift σ).injective).trans h⟩

theorem transitive (p : A ∈ J.powersetCard k) (q : B ∈ J.powersetCard k) :
    ∃ σ : Perm ↥J, A.image (shift σ) = B := by
  obtain ⟨s,h⟩ := mem_powersetCard.mp p
  obtain ⟨r,w⟩ := mem_powersetCard.mp q
  let e := Finset.equivOfCardEq (h.trans w.symm)
  let f (a : ↥A) : ↥J := ⟨a.val,s a.property⟩
  let g (a : ↥A) : ↥J := ⟨(e a).val,r (e a).property⟩
  obtain ⟨σ,move⟩ := Perm.exists_extending_pair f g
    (fun _ _ h => Subtype.ext (congrArg (fun u : ↥J => u.val) h))
    (fun _ _ h => e.injective (Subtype.ext (congrArg (fun u : ↥J => u.val) h)))
  refine ⟨σ,eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_⟩
  · intro a t
    rw [shift,Perm.ofSubtype_apply_of_mem σ (s t)]
    change (σ (f ⟨a,t⟩)).val ∈ B
    rw [move]
    exact (e ⟨a,t⟩).property
  rw [card_image_of_injective _ (shift σ).injective,w,h]

theorem uniform_point (p : z ∈ J) (s : A ⊆ J) :
    (univ.filter (fun σ : Perm ↥J => shift σ z ∈ A)).card * J.card =
      A.card * (univ : Finset (Perm ↥J)).card := by
  apply uniform s (fun σ : Perm ↥J => shift σ z) (fun σ => shift_mem σ p)
  intro b hb c hc
  let τ : Perm ↥J := Equiv.swap ⟨b,hb⟩ ⟨c,hc⟩
  refine ⟨fun σ => τ * σ,fun _ _ h => mul_left_cancel h,?_⟩
  intro σ e
  change shift (τ * σ) z = c
  rw [shift,map_mul,Perm.mul_apply,show Perm.ofSubtype σ z = b from e,
    Perm.ofSubtype_apply_of_mem τ hb]
  unfold τ
  rw [Equiv.swap_apply_left]

theorem uniform_group {X : Finset (Finset ℕ)} (p : A ∈ J.powersetCard k)
    (s : X ⊆ J.powersetCard k) :
    (univ.filter (fun σ : Perm ↥J => A.image (shift σ) ∈ X)).card * (J.powersetCard k).card =
      X.card * (univ : Finset (Perm ↥J)).card := by
  apply uniform s (fun σ : Perm ↥J => A.image (shift σ)) (fun σ => shift_layer σ p)
  intro b hb c hc
  obtain ⟨τ,h⟩ := transitive hb hc
  refine ⟨fun σ => τ * σ,fun _ _ h => mul_left_cancel h,?_⟩
  intro σ e
  change A.image (shift (τ * σ)) = c
  rw [shift,map_mul]
  change A.image (shift τ ∘ shift σ) = c
  rw [← image_image,e,h]

end Erdos338.Overlap.Stencil
