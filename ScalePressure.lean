import ScaleMajority
import ScaleSelect

/-! A modular obstruction to dense matching. No row correspondence is assumed. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

variable {A : Set ℕ} {d : ℕ → ℕ} {J I B : Finset ℕ}
    {k : ℕ} {G : Finset (Finset ℕ)} {φ : Finset ℕ → Finset ℕ} {Y : ℕ → Multiset ℕ}

/-- Only the k-row residues are compared. The modulus needs exactly two binary
places above the highest input scale, independent of the arity. Some all-clean
group overshoots its prescribed mass by at least that modulus. -/
theorem dense_overload (ok : Aligned A) (inc : StrictMono d) (power : ∀ i ∈ I, 4^(d i) ∈ A)
    (pos : 0 < k) (hm : width k ≤ J.card) (bs : B ⊆ J) (bc : 2*B.card ≤ J.card)
    (clean : ∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4)
    (sub : G ⊆ J.powersetCard k)
    (large : factor k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card)
    (into : ∀ e ∈ G, φ e ∈ I.powersetCard k)
    (inj : Set.InjOn φ (G : Set (Finset ℕ)))
    (test : ∀ e ∈ G, (∑ i ∈ φ e, weight d i) ≡ (∑ i ∈ e, (Y i).sum) [MOD dial I d]) :
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ j ∈ φ E, weight d j) < dial I d ∧
      (∑ j ∈ φ E, weight d j) + dial I d ≤ ∑ j ∈ E, (Y j).sum := by
  obtain ⟨m,w,full,many⟩ := majority_block hm sub large bs bc
  obtain ⟨s,sz⟩ := mem_powersetCard.mp w
  have within : m \ B ⊆ J \ B := sdiff_subset_sdiff s Subset.rfl
  have block : ResidueBlock I m k d (fun i => (Y i).sum) φ :=
    ⟨inc,fun e h => into e (full h),inj.mono (coe_subset.mpr full),fun e h => test e (full h)⟩
  obtain ⟨E,h,f,p,q⟩ := block_overload ok power block pos sz.ge many (fun i u => clean i (within u))
  exact ⟨E,full h,f.trans within,p,q⟩

/-- Count a group whenever it matches modulo the fixed power of four.
For groups containing only clean positions, allow up to five times the input
mass. There is no mass bound on groups meeting B. -/
theorem packing_bound (ok : Aligned A) (inc : StrictMono d) (power : ∀ i ∈ I, 4^(d i) ∈ A)
    (pos : 0 < k) (hm : width k ≤ J.card) (bs : B ⊆ J) (bc : 2*B.card ≤ J.card)
    (clean : ∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4)
    (sub : G ⊆ J.powersetCard k) (into : ∀ e ∈ G, φ e ∈ I.powersetCard k)
    (inj : Set.InjOn φ (G : Set (Finset ℕ)))
    (test : ∀ e ∈ G, (∑ i ∈ φ e, weight d i) ≡ (∑ i ∈ e, (Y i).sum) [MOD dial I d])
    (cap : ∀ e ∈ G, e ⊆ J \ B → (∑ i ∈ e, (Y i).sum) ≤ 5 * (∑ i ∈ φ e, weight d i)) :
    (J.powersetCard k).card ≤ factor k * ((J.powersetCard k) \ G).card := by
  by_contra! large
  obtain ⟨E,h,z,p,q⟩ := dense_overload ok inc power pos hm bs bc clean sub large into inj test
  have := cap E h z
  omega

end Erdos338.Overlap.Scales
