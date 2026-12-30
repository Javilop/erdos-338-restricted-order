import ShiftOrders
import ShiftTransfer

/-!
For arbitrarily late translates count the previous first slots hit
by a sum of two different entries in the second column. The scalar
bound forces a clique on any challenge, with no exception search.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical

variable {g : Network} {N b r : ℕ} {Z Q : ℕ → Prop}

/-- Only membership in the given set occurs in this condition. -/
def rate (A : Set ℕ) (r : ℕ) : Prop := Light (readP A) (readQ A) r

theorem read_rate (h : ¬Q 0) : rate (family N Q) r ↔ Light (source N) Q r := by
  obtain ⟨left,right⟩ := columns (N:=N) h
  rw [rate,left,right]

/-- One observed column works on its entire prefix. There is no assumption
at all on subsequent columns, or even on the eventual answer. -/
theorem local_game (hq : Layout g N b Z Q) {t : ℕ}
    (nt : N ≤ t) (small : (neighbours (source N) Q t).card ≤ r)
    {x : ℕ → ℕ} (inc : StrictMono x)
    (bound : ∀ i < 2*r+9, x i < line (pp t 0)) :
    tetrahedron (family N Q) 3 x (2*r+9) := by
  rw [show 2*r+9 = 2*(r+2)+5 by omega] at bound ⊢
  exact force (transfer hq nt small) inc bound

/-- Each challenge can use a different translate. -/
theorem game (hq : Layout g N b Z Q) (h : rate (family N Q) r)
    {x : ℕ → ℕ} (inc : StrictMono x) : tetrahedron (family N Q) 3 x (2*r+9) := by
  obtain ⟨t,late,_,small⟩ := (read_rate hq.pos).mp h (N+x (2*r+9))
  apply local_game hq (show N ≤ t by omega) small inc
  intro i hi
  have := inc hi
  have := pp_large t 0
  unfold line
  omega

theorem positive (hq : Layout g N b Z Q) (h : rate (family N Q) r) :
    restrictedOrder (family N Q) = 3 :=
  three ⟨2*r+9,fun _ inc _ => game hq h inc⟩

/-- The converse uses the supply of columns with no earlier contacts. -/
theorem sparse (hq : Layout g N b Z Q) (clear : Clear g)
    {K : ℕ} (tail : ∀ i, K ≤ i → ¬Z i) : rate (family N Q) K := by
  rw [read_rate hq.pos]
  intro M
  obtain ⟨j,hj,free⟩ := clear (N+K+M)
  have nj : N ≤ j := by omega
  refine ⟨j,by omega,⟨j,0,nj,Nat.zero_le _,rfl⟩,?_⟩
  have sub : neighbours (source N) Q j ⊆ range K := by
    intro i hi
    obtain ⟨before,⟨src,edge⟩⟩ := mem_filter.mp hi
    obtain ⟨a,k,na,hk,eq⟩ := src
    have ni : N ≤ i := (locate_cell (Nat.zero_le _) hk eq).symm ▸ na
    rcases (hub_edge hq ni nj (Nat.zero_le _) (Nat.zero_le _)).mp edge with zi|zj|hit
    · exact mem_range.mpr (lt_of_not_ge (fun ge => tail i ge zi))
    · exact (tail j (by omega) zj).elim
    · exact (free i (mem_range.mp before) hit).elim
  exact (card_le_card sub).trans (card_range _).le

theorem negative (hq : Layout g N b Z Q) (clear : Clear g)
    (h : ¬∃ r, rate (family N Q) r) : restrictedOrder (family N Q) = 4 := by
  apply four hq
  by_contra! bounded
  obtain ⟨K,tail⟩ := bounded
  exact h ⟨K,sparse hq clear tail⟩

theorem decision (hq : Layout g N b Z Q) (clear : Clear g) :
    basisOrder (family N Q) = 3 ∧
    (restrictedOrder (family N Q) = basisOrder (family N Q) ↔
      ∃ r, rate (family N Q) r) ∧
    (restrictedOrder (family N Q) = 4 ↔ ¬∃ r, rate (family N Q) r) := by
  have low : basisOrder (family N Q) = 3 :=
    orderValue (source N) Q (fun _ => False) (fun _ => False)
  refine ⟨low,?_,?_⟩
  · rw [low]
    constructor
    · intro yes
      by_contra no
      rw [negative hq clear no] at yes
      contradiction
    · rintro ⟨r,h⟩
      exact positive hq h
  · refine ⟨?_,negative hq clear⟩
    rintro no ⟨r,h⟩
    rw [positive hq h] at no
    contradiction

end Erdos338.Four.Pair.Shift
