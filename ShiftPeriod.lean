import ShiftHub
import ShiftMeter

/-!
For the comb, every earlier contact at an even column comes from
one of the two selected cells. Periodicity transports that contact
to the fixed test column. No classification of the selected cells,
or of missing totals, is needed for the forward test.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical

def comb : Network where
  lo i := if i%2 = 0 then 0 else i
  hi i := i+1
  lt i := by split <;> omega
  cap _ := le_rfl

variable {N T i j : ℕ}

theorem comb_gap (ij : i < j) (even : j%2 = 0) : ¬Touch comb i j := by
  simp only [Touch, comb, ite_eq_left even]
  split <;> omega

theorem comb_clear : Clear comb := by
  intro M
  exact ⟨2*M,by omega,fun _ ij => comb_gap ij (by omega)⟩

private theorem cell_zero : source N (pp i 0) ↔ N ≤ i := by
  constructor
  · rintro ⟨a,k,na,hk,eq⟩
    have := locate_cell (by omega : 0 ≤ i+1) hk eq
    omega
  · exact fun ni => ⟨i,0,ni,by omega,rfl⟩

variable {b : ℕ} {Z Q : ℕ → Prop}

/-- Exact local description of an incidence in an even column. -/
theorem comb_even (hq : Layout comb N b Z Q)
    (ni : N ≤ i) (ij : i < j) (even : j%2 = 0) :
    pairs Q (pp i 0 + pp j 0) ↔ Z i ∨ Z j := by
  rw [hub_edge hq ni (by omega) (by omega) (by omega), or_iff_left (comb_gap ij even)]

private theorem phase (ht : 0 < T) (per : ∀ i ≥ N, Z (i+T) ↔ Z i)
    (ni : N ≤ i) (zi : Z i) : ∃ t, N ≤ t ∧ t < N+T ∧ Z t := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases small : i < N+T
    · exact ⟨i,ni,small,zi⟩
    have earlier : Z (i-T) := (per (i-T) (by omega)).mp (by rwa [show i-T+T=i by omega])
    exact ih (i-T) (by omega) (by omega) earlier

private theorem repeat_point (ht : 0 < T) (per : ∀ i ≥ N, Z (i+T) ↔ Z i)
    (ni : N ≤ i) (zi : Z i) (M : ℕ) : ∃ t, N ≤ t ∧ M ≤ t ∧ Z t := by
  induction M with
  | zero => exact ⟨i,ni,by omega,zi⟩
  | succ M ih =>
    obtain ⟨t,nt,mt,zt⟩ := ih
    exact ⟨t+T,by omega,by omega,(per t nt).mpr zt⟩

private theorem edge_of_mark (hq : Layout comb N b Z Q)
    (ni : N ≤ i) (ij : i < j) (zi : Z i) :
    i ∈ neighbours (source N) Q j := by
  refine mem_filter.mpr ⟨mem_range.mpr ij,cell_zero.mpr ni,?_⟩
  exact (hub_edge hq ni (by omega) (by omega) (by omega)).mpr (Or.inl zi)

/-- An incidence from any even column transfers to the test column,
with the new row index in the first period. -/
theorem even_transport (hq : Layout comb N b Z Q) (ht : 0 < T)
    (per : ∀ i ≥ N, Z (i+T) ↔ Z i) (nj : N ≤ j) (even : j%2 = 0)
    (hit : (neighbours (source N) Q j).Nonempty) :
    ∃ t, N ≤ t ∧ t < N+T ∧ t ∈ neighbours (source N) Q (2*(N+T)) := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨small,src,pair⟩ := mem_filter.mp hi
  have ij := mem_range.mp small
  have ni := cell_zero.mp src
  have localPoint : ∃ t, N ≤ t ∧ t < N+T ∧ Z t := by
    rcases (comb_even hq ni ij even).mp pair with zi|zj
    · exact phase ht per ni zi
    · exact phase ht per nj zj
  obtain ⟨t,nt,lt,zt⟩ := localPoint
  exact ⟨t,nt,lt,edge_of_mark hq nt (by omega) zt⟩

theorem periodic_bad (hq : Layout comb N b Z Q) (ht : 0 < T)
    (per : ∀ i ≥ N, Z (i+T) ↔ Z i)
    (bad : (neighbours (source N) Q (2*(N+T))).card ≠ 0) :
    ∀ M, ∃ i, M ≤ i ∧ Z i := by
  intro M
  obtain ⟨t,mem⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
  obtain ⟨lt,src,pair⟩ := mem_filter.mp mem
  have nt := cell_zero.mp src
  have pts : ∃ x, N ≤ x ∧ M ≤ x ∧ Z x := by
    rcases (comb_even hq nt (mem_range.mp lt) (by omega)).mp pair with zt|zj
    · exact repeat_point ht per nt zt M
    · exact repeat_point ht per (by omega) zj M
  obtain ⟨x,_,mx,zx⟩ := pts
  exact ⟨x,mx,zx⟩

/-- A single finite column detects the existence of arbitrarily late
empty columns. The forward implication uses only incidence transport. -/
theorem periodic (hq : Layout comb N b Z Q) (ht : 0 < T)
    (per : ∀ i ≥ N, Z (i+T) ↔ Z i) :
    (neighbours (source N) Q (2*(N+T))).card = 0 ↔ Light (source N) Q 0 := by
  constructor
  · intro test M
    refine ⟨2*(N+M),by omega,cell_zero.mpr (by omega),?_⟩
    by_contra! hit
    obtain ⟨t,_,_,mem⟩ := even_transport hq ht per
      (j:=2*(N+M)) (by omega) (by omega) (card_pos.mp hit)
    have pos := card_pos.mpr (show (neighbours (source N) Q (2*(N+T))).Nonempty from ⟨t,mem⟩)
    omega
  · intro light
    by_contra bad
    obtain ⟨i,ni,zi⟩ := periodic_bad hq ht per bad N
    obtain ⟨j,ij,_,empty⟩ := light (i+1)
    have mem := edge_of_mark hq ni (j:=j) (by omega) zi
    have pos := card_pos.mpr (show (neighbours (source N) Q j).Nonempty from ⟨i,mem⟩)
    omega

end Erdos338.Four.Pair.Shift
