module

public import RigidityCore

/-! Choose a diagonal of alternative exchanges avoiding one prescribed point. -/
@[expose] public section
set_option autoImplicit false
namespace Erdos338.Overlap
open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {m E : Finset ι} {k : ℕ} {x : κ → ℕ} {t : ι → ℕ} {φ : Finset ι → Finset κ}
  {i j z w : ι}

theorem alternatives (e : E ∈ m.powersetCard k) (q : z ∈ m \ E) (hm : 2*k+1 ≤ m.card) :
    ∃ g : ι → ι, Set.InjOn g E ∧ ∀ i ∈ E, g i ∈ m \ E ∧ g i ≠ z := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp e
  have cmp : Fintype.card ↥E ≤ Fintype.card ↥((m \ E).erase z) := by
    rw [Fintype.card_coe,Fintype.card_coe,card_erase_of_mem q,card_sdiff_of_subset sub]
    omega
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le cmp
  let g (i : ι) := if h : i ∈ E then (d ⟨i,h⟩).val else z
  have at_i (i : ι) (h : i ∈ E) : g i = (d ⟨i,h⟩).val := dite_eq_left h
  refine ⟨g,?_,?_⟩
  · intro i p j r h
    rw [at_i i p,at_i j r] at h
    exact congrArg Subtype.val (d.injective (Subtype.ext h))
  intro i p
  rw [at_i i p]
  exact (mem_erase.mp (d ⟨i,p⟩).property).symm

namespace FullMatch

variable (R : FullMatch m k x t φ)
include R

/-- Choose one lost label on each diagonal exchange. They exhaust the old labels
and each survives every off-diagonal exchange into the fixed column z. -/
theorem diagonal (e : E ∈ m.powersetCard k) (q : z ∈ m \ E) (pos : 0 < k)
    {g : ι → ι} (inj : Set.InjOn g E) (outs : ∀ i ∈ E, g i ∈ m \ E ∧ g i ≠ z) :
    ∃ f : ι → κ, Set.InjOn f E ∧ E.image f = φ E ∧
      ∀ i ∈ E, (φ E).erase (f i) ⊆ φ (replaceAt E i z) := by
  obtain ⟨r,_⟩ := card_pos.mp (show 0 < (φ E).card by rw [R.size E e]; exact pos)
  let nonempty : Nonempty κ := ⟨r⟩
  choose! f s l using fun (i : ι) (p : i ∈ E) => R.loss e p (outs i p).1
  have one : Set.InjOn f E := by
    intro i p j r h
    by_contra n
    have d : g i ≠ g j := fun u => n (inj p r u)
    exact l j r (h ▸ R.crosses e p r (outs i p).1 (outs j r).1 n d (s i p) (l i p))
  have onto : E.image f = φ E := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr s) ?_
    rw [card_image_of_injOn one,R.size E e,(mem_powersetCard.mp e).2]
  refine ⟨f,one,onto,?_⟩
  intro i p u h
  obtain ⟨n,h'⟩ := mem_erase.mp h
  obtain ⟨j,r,rfl⟩ := mem_image.mp (onto.symm ▸ h' : u ∈ E.image f)
  exact R.crosses e r p (outs j r).1 q (fun a => n (congrArg f a)) (outs j r).2
    (s j r) (l j r)

/-- For fixed z outside E the images of all one-point replacements have
one common new label, and the deleted labels biject E with the old image. -/
theorem star (e : E ∈ m.powersetCard k) (q : z ∈ m \ E)
    (pos : 0 < k) (hm : 2*k+1 ≤ m.card) :
    ∃ (f : ι → κ) (u : κ), Set.InjOn f E ∧ E.image f = φ E ∧ u ∉ φ E ∧
      ∀ i ∈ E, φ (replaceAt E i z) = insert u ((φ E).erase (f i)) := by
  obtain ⟨g,inj,outs⟩ := alternatives e q hm
  obtain ⟨f,one,onto,survive⟩ := R.diagonal e q pos inj outs
  obtain ⟨i,p⟩ := card_pos.mp (show 0 < E.card by rw [(mem_powersetCard.mp e).2]; exact pos)
  obtain ⟨u,common⟩ := R.common e p q (outs i p).1 (outs i p).2.symm
  have fresh : u ∉ φ E := by
    intro a
    obtain ⟨j,r,h⟩ := mem_image.mp (onto.symm ▸ a : u ∈ E.image f)
    obtain ⟨v,b,l⟩ := R.loss e r q
    apply l
    by_cases hv : v = f j
    · rw [hv,h]
      exact common _ r
    exact survive j r (mem_erase.mpr ⟨hv,b⟩)
  refine ⟨f,u,one,onto,fresh,?_⟩
  intro j r
  symm
  refine eq_of_subset_of_card_le (insert_subset (common j r) (survive j r)) ?_
  have b : f j ∈ φ E := onto ▸ mem_image_of_mem f r
  rw [card_insert_of_notMem (fun a => fresh (mem_of_mem_erase a)),card_erase_of_mem b,
    R.size _ (replaceAt_mem e r q),R.size E e]
  omega

end FullMatch
end Erdos338.Overlap
