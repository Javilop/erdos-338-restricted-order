import FixedLaw
import TrianglePair

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

open Stencil
variable {T : Finset (Finset ℕ)}

/-- This conclusion bounds the number of unsuccessful rows in a block.
It does not specify their weights or assume a list of exceptions. -/
theorem one_exception (hk : halterKochPair) (inc : positiveTriangles ⊆ A)
    (f : Flower A 3 R P I) (s : spaced 3 P I) (out : beyond (range 79) P I) :
    (I.filter fun i => ¬liftable A 3 (mass R P i)).card ≤ 1 := by
  have large (i : ℕ) (u : i ∈ I) : 79 ≤ mass R P i := by
    obtain ⟨a,p⟩ := Multiset.card_pos_iff_exists_mem.mp (f.nonempty i u)
    have bound : 79 ≤ a := le_of_not_gt (fun z => out i u a p (mem_range.mpr z))
    exact bound.trans (symbol_le_total (Multiset.mem_add.mpr (.inr p)))
  apply card_le_one.mpr
  intro i p j q
  obtain ⟨pi,ni⟩ := mem_filter.mp p
  obtain ⟨pj,nj⟩ := mem_filter.mp q
  by_contra ne
  have diff : mass R P i ≠ mass R P j := fun e => ne (spaced_injective f s pi pj e)
  exact (two_lifts hk inc (large i pi) (large j pj) diff).elim ni nj

theorem triangles_cover (hk : halterKochPair) (inc : positiveTriangles ⊆ A)
    (sub : T ⊆ (range (2*k+1)).powersetCard k) :
    covers A 3 k (7*(2*k+1)+1) T (range 79) true := by
  intro I sz R P f act high s
  let J := I.filter fun i => liftable A 3 (mass R P i)
  have miss := one_exception hk inc f (s rfl) high
  have tot : J.card + (I.filter fun i => ¬liftable A 3 (mass R P i)).card = I.card :=
    card_filter_add_card_filter_not _
  have supply : sufficient 3 k ≤ J.card := by
    unfold sufficient width
    omega
  exact short_display sub f act (filter_subset _ _) supply fun _ p => (mem_filter.mp p).2

theorem triangles_pass (hk : halterKochPair) (inc : positiveTriangles ⊆ A) (k : ℕ) :
    fixedLaw A 3 k :=
  ⟨range 79, fun _ sub _ => triangles_cover hk inc sub⟩

end
end Erdos338.Overlap
