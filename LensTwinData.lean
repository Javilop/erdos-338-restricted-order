import LensDecision
import LensDigits

/-! Two bases on the same four positive addresses. The five ordinary holes
are shifted by one address when e = 1. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens.Twin

def basePoints := [0, 1099511627808, 1099511660544, 1099545182208, 1133871366144]
def centres := [1082348552208, 532592738304, 532592721936, 532575961104, 549739053072]
def P (i : ℕ) := i ∈ basePoints.tail
def holes (e i : ℕ) := i ∈ centres.map (· + e)
def A (e : ℕ) := basis P P (holes e)
def sizeWorks (e m : ℕ) := ∀ x : ℕ → ℕ, StrictMono x →
  (∀ i < m, collision (A e) 3 (x i)) → tetrahedron (A e) 3 x m

theorem cols (e : ℕ) (small : e ≤ 1) : Columns P P (holes e) := by
  have pos : ¬P 0 := by unfold P; decide +kernel
  have clear : ¬ holes e 0 := by
    obtain rfl|rfl : e = 0 ∨ e = 1 := by omega
    all_goals unfold holes; decide +kernel
  have disjoint : ∀ i, P i → ¬holes e i := by
    have test : ∀ i ∈ basePoints.tail, i ∉ centres.map (· + e) := by
      obtain rfl|rfl : e = 0 ∨ e = 1 := by omega
      all_goals decide +kernel
    exact test
  exact ⟨pos,pos,clear,disjoint,disjoint⟩

end Erdos338.Four.Lens.Twin
