import GreedyRows

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

open Stencil
variable {T : Finset (Finset ℕ)}

def liftable (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧ ∑ a ∈ S, a = n

def sufficient (h k : ℕ) := (2*h+1)*width k

/-- Only the number of available simple lifts matters here. -/
theorem short_display (sub : T ⊆ (range (width k)).powersetCard k)
    (f : Flower A h R P I) (act : ∀ i ∈ I, active A h R (P i))
    (inside : J ⊆ I) (supply : sufficient h k ≤ J.card)
    (can : ∀ i ∈ J, liftable A h (mass R P i)) :
    ∃ Y φ, Display A h k T R P I Y φ := by
  unfold liftable at can
  choose! S mem size wt using can
  have eq (i : ℕ) (hi : i ∈ J) : (S i).val.sum = (R + P i).sum :=
    (Finset.sum_val _).trans (wt i hi)
  choose! a belongs gain using
    fun i hi => private_label (act i (inside hi)) (mem i hi) (size i hi) (eq i hi)
  obtain ⟨B,bin,sz,alone⟩ :=
    choose_private size (petal_injective f inside belongs) (width k) supply
  have bsub : B ⊆ I := bin.trans inside
  obtain ⟨g,inj,land⟩ := Stencil.slots sz.ge
  have within (e : Finset ℕ) (p : e ∈ T) := (mem_powersetCard.mp (sub p)).1
  have hit (e : Finset ℕ) (p : e ∈ T) : e.image g ∈ B.powersetCard k := by
    refine mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun i q => land i (within e p q)),?_⟩
    rw [card_image_of_injOn (inj.mono (coe_subset.mpr (within e p)))]
    exact (mem_powersetCard.mp (sub p)).2
  refine ⟨fun i => (S (g i)).val, fun e => e.image g, fun i p =>
    ⟨mem _ (bin (land i p)), size _ (bin (land i p))⟩, (S (g 0)).nodup,
    fun e p => (mem_powersetCard.mp (hit e p)).2,
    fun e p _ q => bsub ((mem_powersetCard.mp (hit e p)).1 q),?_,?_,?_⟩
  · intro l p r q heq
    change l.image g = r.image g at heq
    ext i
    constructor
    · intro u
      obtain ⟨j,s,e⟩ := mem_image.mp (heq ▸ (mem_image_of_mem g u) : g i ∈ r.image g)
      exact (inj (within r q s) (within l p u) e) ▸ s
    intro u
    obtain ⟨j,s,e⟩ := mem_image.mp (heq.symm ▸ (mem_image_of_mem g u) : g i ∈ l.image g)
    exact (inj (within l p s) (within r q u) e) ▸ s
  · intro e p
    obtain ⟨D,s,b⟩ := extra_support (Y:=fun i => (S i).val) f bsub a
      (fun i hi => belongs i (bin hi)) (fun i hi => gain i (bin hi))
      (fun i hi j hj ne => alone i hi j hj ne) _ (hit e p)
    refine ⟨D,s,fun v q => ?_⟩
    have le := b v q
    rw [sum_image (inj.mono (coe_subset.mpr (within e p)))] at le
    exact le
  intro e p
  rw [sum_image (inj.mono (coe_subset.mpr (within e p)))]
  exact sum_congr rfl fun i hi => (eq _ (bin (land i (within e p hi)))).symm

end
end Erdos338.Overlap
