import StencilPath

/-! Three stars recover the weight of the point outside the two sides. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

variable {k z w : ℕ} {G : Finset (Finset ℕ)} {E F : Finset ℕ}
    {x t g : ℕ → ℕ} {φ : Finset ℕ → Finset ℕ}

/-- Two columns based at E force a common entering label. -/
theorem Patch.common (R : Patch G k x t φ) (p : E.Nonempty)
    (q : z ∉ E) (r : w ∉ E) (ne : z ≠ w)
    (left : ∀ i ∈ E, replaceAt E i z ∈ G) (right : ∀ i ∈ E, replaceAt E i w ∈ G) :
    ∃ u, ∀ i ∈ E, u ∈ φ (replaceAt E i z) := by
  obtain ⟨i,a⟩ := p
  have diff : replaceAt E i z ≠ replaceAt E i w := by
    intro h
    have mem : z ∈ replaceAt E i w := h ▸ (mem_insert_self z (E.erase i))
    exact q (mem_of_mem_erase ((mem_insert.mp mem).resolve_left ne))
  obtain ⟨u,h,l⟩ := R.loss (left i a) (right i a) diff
  refine ⟨u,?_⟩
  intro j b
  refine (corner (R.transport (left i a) (right j b) (right i a) (left j b) ?_) h l).1
  have := replaceAt_sum t a q
  have := replaceAt_sum t a r
  have := replaceAt_sum t b q
  have := replaceAt_sum t b r
  omega

/-- The diagonal losses exhaust the old labels. Exchanging a position
for z therefore preserves every label assigned to another position.
The comparison uses a star based at the disjoint opposite side F. -/
theorem Patch.survive (R : Patch G k x t φ) (e : E ∈ G) (f : F ∈ G) (sz : E.card = k)
    (out : ∀ i ∈ E, g i ∉ E) (onto : E.image g = F) (s : Separate E g E φ)
    (q : z ∉ E) (r : z ∉ F) (diag : ∀ i ∈ E, replaceAt E i (g i) ∈ G)
    (left : ∀ i ∈ E, replaceAt E i z ∈ G) (right : ∀ i ∈ F, replaceAt F i z ∈ G) :
    ∃ a : ℕ → ℕ, Set.InjOn a E ∧ E.image a = φ E ∧
      ∀ i ∈ E, (φ E).erase (a i) ⊆ φ (replaceAt E i z) := by
  have diff (i : ℕ) (p : i ∈ E) : E ≠ replaceAt E i (g i) :=
    fun h => out i p (h.symm ▸ (mem_insert_self _ _))
  choose! a inside lost using fun i p => R.loss e (diag i p) (diff i p)
  have keep := fun i p => s i p (a i) (inside i p) (lost i p)
  have inj : Set.InjOn a E := by
    intro i p j t eq
    by_contra ne
    exact lost j t (eq ▸ (keep i p).2 j t ne)
  have full : E.image a = φ E := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr inside) ?_
    rw [card_image_of_injOn inj,R.size E e,sz]
  refine ⟨a,inj,full,?_⟩
  intro i p u h
  obtain ⟨ne,b⟩ := mem_erase.mp h
  obtain ⟨j,d,rfl⟩ := mem_image.mp (full.symm ▸ b : u ∈ E.image a)
  have gone := (keep j d).1
  simp [slide,onto] at gone
  have gi : g i ∈ F := onto ▸ mem_image_of_mem g p
  have opp := R.transport (diag i p) (right (g i) gi) f (left i p) (by
    have := replaceAt_sum t p (out i p)
    have := replaceAt_sum t gi r
    have := replaceAt_sum t p q
    omega)
  exact (corner opp ((keep j d).2 i p (fun h => ne (congrArg a h))) gone).1

theorem Patch.center (R : Patch G k x t φ) (e : E ∈ G) (sz : E.card = k)
    (pos : 0 < k) (q : z ∉ E) (left : ∀ i ∈ E, replaceAt E i z ∈ G)
    {a : ℕ → ℕ} {u : ℕ} (inj : Set.InjOn a E) (onto : E.image a = φ E)
    (keep : ∀ i ∈ E, (φ E).erase (a i) ⊆ φ (replaceAt E i z))
    (enter : ∀ i ∈ E, u ∈ φ (replaceAt E i z)) : x u = t z := by
  have fresh : u ∉ φ E := by
    intro h
    obtain ⟨j,p,l⟩ := mem_image.mp (onto.symm ▸ h : u ∈ E.image a)
    obtain ⟨v,b,n⟩ := R.loss e (left j p) (fun d => q (d.symm ▸ mem_insert_self _ _))
    apply n
    by_cases c : v = a j
    · rw [c,l]
      exact enter j p
    exact keep j p (mem_erase.mpr ⟨c,b⟩)
  have line (i : ℕ) (p : i ∈ E) : t i + x u = x (a i) + t z := by
    have mem : a i ∈ φ E := onto ▸ mem_image_of_mem a p
    have image : φ (replaceAt E i z) = insert u ((φ E).erase (a i)) := by
      symm
      refine eq_of_subset_of_card_le (insert_subset (enter i p) (keep i p)) ?_
      rw [card_insert_of_notMem (fun h => fresh (mem_of_mem_erase h)),card_erase_of_mem mem,
        R.size _ (left i p),R.size E e]
      omega
    have h := R.wt _ (left i p)
    rw [image,sum_insert (fun h => fresh (mem_of_mem_erase h))] at h
    have := sum_erase_add (φ E) x mem
    have := replaceAt_sum t p q
    have := R.wt E e
    omega
  have agree : (∑ i ∈ E, x (a i)) = ∑ j ∈ E, t j := by
    rw [← sum_image inj,onto,R.wt _ e]
  have total := sum_congr (show E = E from rfl) line
  rw [sum_add_distrib,sum_add_distrib,agree,sum_const,sum_const,Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul,sz] at total
  exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel total)

end Erdos338.Overlap.Stencil
