module

public import RigidityLabels

/-! Finite inverse theorem for the sums over all k-subsets of a set of positions. -/
@[expose] public section
set_option autoImplicit false
namespace Erdos338.Overlap
open Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {m E : Finset ι} {k : ℕ} {x : κ → ℕ} {t : ι → ℕ} {φ : Finset ι → Finset κ}
  {i j z w : ι}

/-- The bijection at a fixed base preserves the weight of each point.
The common label of the entering point also has its prescribed weight. -/
theorem FullMatch.weights (R : FullMatch m k x t φ) (e : E ∈ m.powersetCard k)
    (q : z ∈ m \ E) (pos : 0 < k) (hm : 2*k+1 ≤ m.card) :
    ∃ (f : ι → κ) (u : κ), Set.InjOn f E ∧ E.image f = φ E ∧ u ∉ φ E ∧
      x u = t z ∧ ∀ i ∈ E, x (f i) = t i := by
  obtain ⟨f,u,one,onto,out,star⟩ := R.star e q pos hm
  have base := R.wt E e
  have line (i : ι) (p : i ∈ E) : t i + x u = x (f i) + t z := by
    have mem : f i ∈ φ E := onto ▸ mem_image_of_mem f p
    have so := R.wt _ (replaceAt_mem e p q)
    rw [star i p, sum_insert (fun h => out (mem_of_mem_erase h))] at so
    have := sum_erase_add (φ E) x mem
    have := replaceAt_sum t p (mem_sdiff.mp q).2
    omega
  have agree : (∑ i ∈ E, x (f i)) = ∑ j ∈ E, t j := by
    rw [← sum_image one,onto]
    exact base
  have total := sum_congr (show E = E from rfl) line
  rw [sum_add_distrib,sum_add_distrib,agree,sum_const,sum_const,Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul,(mem_powersetCard.mp e).2] at total
  have exact_u := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel total)
  refine ⟨f,u,one,onto,out,exact_u,?_⟩
  intro i p
  have := line i p
  omega

/-- Every position can serve as the entering point at some base. -/
theorem FullMatch.realize (R : FullMatch m k x t φ) (pos : 0 < k) (hm : 2*k+1 ≤ m.card)
    (p : z ∈ m) : ∃ u, x u = t z := by
  have room : k ≤ (m.erase z).card := by rw [card_erase_of_mem p]; omega
  obtain ⟨E,s,sz⟩ := le_card_iff_exists_subset_card.mp room
  have e : E ∈ m.powersetCard k := mem_powersetCard.mpr ⟨s.trans (erase_subset _ _),sz⟩
  have q : z ∈ m \ E := mem_sdiff.mpr ⟨p,fun b => notMem_erase _ _ (s b)⟩
  obtain ⟨_,u,_,_,_,h,_⟩ := R.weights e q pos hm
  exact ⟨u,h⟩

/-- Complete injective matching of k-subsets with equal sums under the stated
Sidon condition forces every position weight to occur among the label weights. -/
theorem rigid {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {k : ℕ}
    (hk : 2 ≤ k) (m : Finset ι) (hm : 2*k+1 ≤ m.card) (x : κ → ℕ) (t : ι → ℕ)
    (sid : ∀ a b c d : Finset κ, a.card = k → b.card = k → c.card = k → d.card = k →
      (∑ i ∈ a, x i) + (∑ i ∈ b, x i) = (∑ i ∈ c, x i) + (∑ i ∈ d, x i) →
      a.val + b.val = c.val + d.val)
    (φ : Finset ι → Finset κ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard k : Set (Finset ι))) :
    ∀ i ∈ m, ∃ j, x j = t i := by
  have R : FullMatch m k x t φ := ⟨sid,size,wt,inj⟩
  exact fun _ h => R.realize (by omega) hm h

end Erdos338.Overlap
