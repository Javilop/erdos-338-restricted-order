import ShiftHub
import ShiftMeter
import ShiftOrders

/-!
A single successful translate can occur arbitrarily late at restricted
order four. The entire sequence of earlier neighbour sets and all basis
membership bits needed by these tests are preserved.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift
open Finset
open scoped Classical

variable {g : Network} {N b t i k : ℕ}

/-- Every change to the second column is made in a cell strictly after t. -/
def delayed (g : Network) (N b t : ℕ) : ℕ → Prop :=
  hub g N b (fun i => t < i)

private theorem beyond (hi : t < i) (k : ℕ) : 2*pp t 0 < pp i k := by
  have sq : (t+2)^2 ≤ (i+2)^2 := by
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  let a := 4*((t+2)^2+t+2)+2
  have low : 32^(4*((t+2)^2+0)+3) ≤ (32 : ℕ)^a :=
    Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  have jump : 32^(a+1) ≤ (32 : ℕ)^(4*((i+2)^2+i+2)+2) :=
    Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  rw [Nat.pow_succ] at jump
  have pos : 0 < (32 : ℕ)^a := Nat.pow_pos (by decide)
  have tail : 0 < (32 : ℕ)^(4*((i+2)^2+k)+3) := Nat.pow_pos (by decide)
  unfold pp
  unfold a at low jump pos
  omega

private theorem initial {n : ℕ} (hn : n ≤ 2*pp t 0) :
    delayed g N b t n ↔ core g N b n := by
  refine ⟨?_,Or.inl⟩
  rintro (good | ⟨i,k,_,_,hi,eq⟩)
  · exact good
  · have := beyond hi k
    rcases eq with eq | eq <;> omega

/-- Even the full basis prefix through the last possible query of the
test at t agrees with the unmodified core. -/
theorem delayed_prefix {n : ℕ} (hn : n ≤ 120*(2*pp t 0)+3) :
    n ∈ family N (delayed g N b t) ↔ n ∈ family N (core g N b) := by
  unfold family basis
  simp only [Set.mem_ofPred_eq]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_)))
  apply exists_congr
  intro z
  by_cases eq : n = 3*z
  · have same := initial (g:=g) (N:=N) (b:=b) (t:=t) (n:=z/40) (by omega)
    simp only [column,same]
  · simp [eq]

private theorem initialPairs {n : ℕ} (hn : n ≤ 2*pp t 0) :
    pairs (delayed g N b t) n ↔ pairs (core g N b) n := by
  constructor
  · rintro ⟨u,v,hu,hv,ne,eq⟩
    exact ⟨u,v,(initial (by omega)).mp hu,(initial (by omega)).mp hv,ne,eq⟩
  · rintro ⟨u,v,hu,hv,ne,eq⟩
    exact ⟨u,v,Or.inl hu,Or.inl hv,ne,eq⟩

/-- The two columns give exactly the same neighbour sets through t. -/
theorem delayed_neighbours {j : ℕ} (hj : j ≤ t) :
    neighbours (source N) (delayed g N b t) j =
      neighbours (source N) (core g N b) j := by
  have le : pp j 0 ≤ pp t 0 := by
    rcases hj.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact (pp_cross lt (Nat.zero_le _) 0).le
  ext i
  simp only [neighbours,mem_filter,mem_range]
  by_cases ij : i < j
  · have := pp_cross ij (Nat.zero_le _) 0
    rw [initialPairs (by omega)]
  · simp [ij]

/-- A prescribed cell having no earlier contacts passes the local test
with count zero. All later cells may still force order four. -/
theorem decoy_at (hb : 0 < b) (bb : b < 17) (nt : N ≤ t)
    (free : ∀ i, i < t → ¬ Touch g i t) :
    Layout g N b (fun i => t < i) (delayed g N b t) ∧
      (neighbours (source N) (delayed g N b t) t).card = 0 ∧
      restrictedOrder (family N (delayed g N b t)) = 4 := by
  have layout := hub_minimal g N (fun i => t < i) hb bb
  refine ⟨layout,?_,four layout ?_⟩
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨before,⟨a,k,na,hk,eq⟩,edge⟩ := mem_filter.mp hi
    have it := mem_range.mp before
    have ni : N ≤ i := (locate_cell (Nat.zero_le _) hk eq).symm ▸ na
    rcases (hub_edge layout ni nt (Nat.zero_le _) (Nat.zero_le _)).mp edge with
      late | late | touch
    · exact (Nat.not_lt_of_ge it.le) late
    · exact Nat.lt_irrefl _ late
    · exact free i it touch
  · exact fun M => ⟨t+M+1,by omega,by omega⟩

/-- Neither one late count nor any prescribed membership prefix
certifies the eventual order. -/
theorem decoy {g : Network} (clear : Clear g) (N : ℕ) {b : ℕ}
    (hb : 0 < b) (bb : b < 17) (M : ℕ) :
    ∃ t ≥ N+M, ∃ Z Q, Layout g N b Z Q ∧
      (neighbours (source N) Q t).card = 0 ∧
      restrictedOrder (family N Q) = 4 ∧
      (∀ n ≤ M, n ∈ family N Q ↔ n ∈ family N (core g N b)) := by
  obtain ⟨t,late,free⟩ := clear (N+M)
  obtain ⟨layout,zero,fourth⟩ := decoy_at hb bb (show N ≤ t by omega) free
  refine ⟨t,late,_,_,layout,zero,fourth,?_⟩
  intro n hn
  have := pp_large t 0
  exact delayed_prefix (by omega)

end Erdos338.Four.Pair.Shift
