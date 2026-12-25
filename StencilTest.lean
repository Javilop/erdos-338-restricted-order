import StencilStars

/-! An exact inverse test with at most five groups per slot. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

variable {k z : ℕ} {E J : Finset ℕ}

def star (E : Finset ℕ) (z : ℕ) := E.image (fun i => replaceAt E i z)

theorem star_member {i : ℕ} (p : i ∈ E) : replaceAt E i z ∈ star E z :=
  mem_image_of_mem (fun j => replaceAt E j z) p

theorem star_subset (e : E ∈ J.powersetCard k) (p : z ∈ J \ E) :
    star E z ⊆ J.powersetCard k :=
  image_subset_iff.mpr (fun _ q => replaceAt_mem e q p)

theorem star_card (E : Finset ℕ) (z : ℕ) : (star E z).card ≤ E.card := card_image_le

/-- The selected groups depend on J, k and the marked point alone. -/
theorem template (pos : 0 < k) (hm : width k ≤ J.card) (p : z ∈ J) :
    ∃ T ⊆ J.powersetCard k, T.card ≤ 5*k ∧
      ∀ ⦃x t φ⦄, Patch T k x t φ → ∃ e ∈ T, ∃ u ∈ φ e, x u = t z := by
  have room : k ≤ (J.erase z).card := by
    rw [card_erase_of_mem p]
    unfold width at hm
    omega
  obtain ⟨E,s,sz⟩ := le_card_iff_exists_subset_card.mp room
  have e : E ∈ J.powersetCard k := mem_powersetCard.mpr ⟨s.trans (erase_subset _ _),sz⟩
  have nz : z ∉ E := fun h => notMem_erase _ _ (s h)
  have q := mem_sdiff.mpr ⟨p,nz⟩
  obtain ⟨g,inj,out⟩ := alternatives e q hm
  let F := E.image g
  have sf : F.card = k := (card_image_of_injOn inj).trans sz
  have f : F ∈ J.powersetCard k := mem_powersetCard.mpr
    ⟨image_subset_iff.mpr (fun i h => (mem_sdiff.mp (out i h).1).1),sf⟩
  have nf : z ∉ F := by
    intro h
    obtain ⟨i,r,eq⟩ := mem_image.mp h
    exact (out i r).2 eq
  have ne := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨i,r⟩ := ne
  obtain ⟨C,c,a,b,d,v,old⟩ := diagonal_path e inj (fun j h => (out j h).1) (Subset.refl E)
  have fin : F ∈ C := by simpa [slide,F] using b
  let T := ((C ∪ star E z) ∪ star E (g i)) ∪ star F z
  have l : C ∪ star E z ⊆ T := fun _ h => mem_union_left _ (mem_union_left _ h)
  have base : C ⊆ T := fun _ h => l (mem_union_left _ h)
  refine ⟨T,union_subset (union_subset (union_subset c (star_subset e q))
    (star_subset e (out i r).1)) (star_subset f (mem_sdiff.mpr ⟨p,nf⟩)),?_,?_⟩
  · have := card_union_le C (star E z)
    have := card_union_le (C ∪ star E z) (star E (g i))
    have := card_union_le ((C ∪ star E z) ∪ star E (g i)) (star F z)
    have := star_card E z
    have := star_card E (g i)
    have := star_card F z
    unfold T
    omega
  intro x t φ R
  have left (j : ℕ) (h : j ∈ E) : replaceAt E j z ∈ T := l (mem_union_right _ (star_member h))
  have right (j : ℕ) (h : j ∈ E) : replaceAt E j (g i) ∈ T :=
    mem_union_left _ (mem_union_right _ (star_member h))
  obtain ⟨u,enter⟩ := R.common ⟨i,r⟩ nz (mem_sdiff.mp (out i r).1).2 (out i r).2.symm left right
  obtain ⟨a',one,onto,keep⟩ := R.survive (base a) (base fin) sz
    (fun j h => (mem_sdiff.mp (out j h).1).2) rfl (old (R.restrict base)) nz nf
    (fun j h => base (d j h)) left (fun _ h => mem_union_right _ (star_member h))
  exact ⟨_,left i r,u,enter i r,R.center (base a) sz pos nz left one onto keep enter⟩

end Erdos338.Overlap.Stencil
