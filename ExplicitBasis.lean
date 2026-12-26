import Three

/-!
The explicit basis in the sharpness example. The exact restricted order
uses one extra representation at each deleted endpoint.
-/
set_option autoImplicit false
namespace Erdos338.Four.Sharp
open Finset
open scoped Classical
noncomputable section

theorem triple (i : ℕ) : 2*scale i ∈ resSumset B 3 := by
  have hs := size i
  have p : scale i ∈ B := kept (i:=i) (by omega) le_rfl
  have q : scale i-1 ∈ B := kept (i:=i) (by omega) (by omega)
  have r : 1 ∈ B := by
    refine ⟨by decide,?_⟩
    intro j
    exact Or.inl (by have := size j; omega)
  have ne : scale i ∉ ({scale i-1,1} : Finset ℕ) := by simp; omega
  have ne' : scale i-1 ≠ 1 := by omega
  refine ⟨{scale i,scale i-1,1},?_,card_le_three,?_⟩
  · intro j h
    simp at h
    rcases h with rfl|rfl|rfl <;> assumption
  · rw [sum_insert ne,sum_pair ne']
    omega

theorem exact_orders : basisOrder B = 2 ∧ restrictedOrder B = 3 := by
  have upper : HasRestrictedOrder B 3 := by
    refine Filter.eventually_atTop.mpr ⟨1,?_⟩
    intro n p
    by_cases h : ∃ i, n=2*scale i
    · obtain ⟨i,rfl⟩ := h
      exact triple i
    obtain ⟨S,u,sz,e⟩ := good p (not_exists.mp h)
    exact ⟨S,u,by omega,e⟩
  constructor
  · refine le_antisymm (basisOrder_le ordinary) ?_
    exact le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr (minimum t ht)
  · refine le_antisymm (restrictedOrder_le upper) ?_
    refine le_iInf fun t => le_iInf fun ht => ?_
    change ((3 : ℕ) : ℕ∞) ≤ (t : ℕ∞)
    apply ENat.natCast_le_natCast.mpr
    by_contra f
    obtain ⟨N,g⟩ := Filter.eventually_atTop.mp ht
    have hi : N+1 < scale N := Nat.lt_pow_self (by decide)
    obtain ⟨S,u,sz,e⟩ := g (2*scale N) (by omega)
    exact bad N ⟨S,u,by omega,e⟩


/-- A single named statement, including the actual set and all six-input
tests. No condition on the inputs other than strict increase and positivity
is required for the triangle. -/
theorem explicit_counterexample :
    B = {n : ℕ | 0<n ∧ ∀ j : ℕ, n ≤ 8^(j+1) ∨ 2*8^(j+1)<n} ∧
    basisOrder B = 2 ∧ restrictedOrder B = 3 ∧
    (∀ i : ℕ, 2*8^(i+1) ∉ resSumset B 2) ∧
    (∀ x : ℕ → ℕ, StrictMono x → (∀ i < 6, 0<x i) → triangle B 2 x 6) ∧
    threeTest B 2 ∧ ¬ test B 2 := by
  refine ⟨rfl,exact_orders.1,exact_orders.2,bad,six,passes,?_⟩
  exact fun h => different ((Four.eq_order B ⟨2,ordinary⟩).mpr ⟨2,ordinary,minimum,h⟩)

end
end Erdos338.Four.Sharp
