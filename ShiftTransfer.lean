import ShiftMeter
import ShiftHub

/-!
Use a single later translate to test the cells of a proposed transverse
family. Among three cells missed by the translate, at least one of the
three internal pair sums must be absent, for every choice of slots.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical

variable {g : Network} {N b r : ℕ} {Z Q : ℕ → Prop}

private theorem lower {i k : ℕ} (hk : k ≤ i+1) (h : source N (pp i k)) :
    N ≤ i := by
  obtain ⟨j,l,nj,hl,eq⟩ := h
  exact (locate_cell hk hl eq).symm ▸ nj

/-- In a strictly increasing list with three more entries than the
available neighbours, pick three missed positions in order. -/
private theorem threeOutside {f : Fin (r+3) → ℕ} (inc : StrictMono f)
    {S : Finset ℕ} (small : S.card ≤ r) :
    ∃ u v w, u < v ∧ v < w ∧ f u ∉ S ∧ f v ∉ S ∧ f w ∉ S := by
  let hit := fun i => f i ∈ S
  let A := univ.filter hit
  let B := univ.filter fun i => ¬hit i
  have sub : A.image f ⊆ S := by
    intro n h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  have size := card_le_card sub
  rw [card_image_of_injective A inc.injective] at size
  have both : A.card + B.card = r+3 := by
    rw [show A.card + B.card = (univ : Finset (Fin (r+3))).card from
      card_filter_add_card_filter_not hit]
    simp
  obtain ⟨t,tB,ht⟩ := exists_subset_card_eq (show 3 ≤ B.card by omega)
  let e := t.orderEmbOfFin ht
  have missed (i : Fin 3) : f (e i) ∉ S :=
    (mem_filter.mp (tB (t.orderEmbOfFin_mem ht i))).2
  exact ⟨e 0,e 1,e 2,e.strictMono (by decide),e.strictMono (by decide),
    missed _,missed _,missed _⟩

private theorem contact (hq : Layout g N b Z Q) {i j t k l : ℕ}
    (ni : N ≤ i) (nj : N ≤ j) (nt : N ≤ t) (hk : k ≤ i+1) (hl : l ≤ j+1)
    (missI : ¬ pairs Q (pp i 0 + pp t 0)) (missJ : ¬ pairs Q (pp j 0 + pp t 0))
    (edgeIJ : pairs Q (pp i k + pp j l)) : Touch g i j := by
  rcases (hub_edge hq ni nj hk hl).mp edgeIJ with a | b | touch
  · exact (missI ((hub_edge hq ni nt (Nat.zero_le _) (Nat.zero_le _)).mpr (Or.inl a))).elim
  · exact (missJ ((hub_edge hq nj nt (Nat.zero_le _) (Nat.zero_le _)).mpr (Or.inl b))).elim
  · exact touch

/-- Three non-neighbours of a common translate cannot form a triangle,
even when the internal edges use different slots from those tested. -/
theorem threeAway (hq : Layout g N b Z Q) {i j k t a c e : ℕ}
    (ni : N ≤ i) (nj : N ≤ j) (nk : N ≤ k) (nt : N ≤ t)
    (ha : a ≤ i+1) (hc : c ≤ j+1) (he : e ≤ k+1) (ij : i < j) (jk : j < k)
    (missI : ¬ pairs Q (pp i 0 + pp t 0)) (missJ : ¬ pairs Q (pp j 0 + pp t 0))
    (missK : ¬ pairs Q (pp k 0 + pp t 0))
    (edgeIJ : pairs Q (pp i a + pp j c)) (edgeJK : pairs Q (pp j c + pp k e))
    (edgeIK : pairs Q (pp i a + pp k e)) : False := by
  have u := contact hq ni nj nt ha hc missI missJ edgeIJ
  have v := contact hq nj nk nt hc he missJ missK edgeJK
  have w := contact hq ni nk nt ha he missI missK edgeIK
  have := g.lt i
  have := g.lt j
  have := g.lt k
  unfold Touch at u v w
  omega

/-- Use a single observation. This works even if the global order is four. -/
theorem transfer (hq : Layout g N b Z Q) {t : ℕ}
    (nt : N ≤ t) (small : (neighbours (source N) Q t).card ≤ r) :
    Offer (source N) Q (r+2) t := by
  intro f k inc valid before
  have low (s) := lower (valid s).1 (valid s).2
  have miss {s : Fin (r+3)} (off : f s ∉ neighbours (source N) Q t) :
      ¬ pairs Q (pp (f s) 0 + pp t 0) := by
    intro hit
    have row : source N (pp (f s) 0) := ⟨f s,0,low s,Nat.zero_le _,rfl⟩
    exact off (mem_filter.mpr ⟨mem_range.mpr (before s),row,hit⟩)
  obtain ⟨u,v,w,uv,vw,ou,ov,ow⟩ := threeOutside inc small
  by_cases a : pairs Q (pp (f u) (k u) + pp (f v) (k v))
  case neg => exact ⟨u,v,uv,a⟩
  by_cases b : pairs Q (pp (f v) (k v) + pp (f w) (k w))
  case neg => exact ⟨v,w,vw,b⟩
  refine ⟨u,w,uv.trans vw,?_⟩
  exact threeAway hq (low u) (low v) (low w) nt
    (valid u).1 (valid v).1 (valid w).1 (inc uv) (inc vw)
    (miss ou) (miss ov) (miss ow) a b

end Erdos338.Four.Pair.Shift
