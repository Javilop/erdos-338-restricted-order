import TriangleDisplay

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

theorem tri_residue (a : ℕ) (p : a ∈ positiveTriangles) :
    a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 3 ∨ a % 9 = 6 := by
  obtain ⟨⟨u,eq⟩,_⟩ := p
  have sq : u^2%9 = 0 ∨ u^2%9 = 1 ∨ u^2%9 = 4 ∨ u^2%9 = 7 := by
    rw [Nat.pow_mod]
    rcases (show u%9 = 0 ∨ u%9 = 1 ∨ u%9 = 2 ∨ u%9 = 3 ∨ u%9 = 4 ∨
      u%9 = 5 ∨ u%9 = 6 ∨ u%9 = 7 ∨ u%9 = 8 by omega) with e|e|e|e|e|e|e|e|e <;>
      rw [e] <;> decide
  omega

theorem tri_minimal (ho : HasOrder positiveTriangles h) : 3 ≤ h := by
  by_contra! less
  obtain ⟨N,far⟩ := Filter.eventually_atTop.mp ho
  obtain ⟨S,sub,sz,eq⟩ := far (9*N+5) (by omega)
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with n|n|n
  · rw [Multiset.card_eq_zero.mp n,Multiset.sum_zero] at eq
    omega
  · obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp n
    have := tri_residue x (sub _ (by simp))
    rw [Multiset.sum_singleton] at eq
    omega
  obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp n
  have p := tri_residue x (sub _ (by simp))
  have q := tri_residue y (sub _ (by simp))
  simp only [Multiset.sum_pair] at eq
  omega

theorem triangular_order (hk : halterKochPair) :
    HasOrder positiveTriangles 3 := by
  apply order_of_restricted
  apply Filter.eventually_atTop.mpr
  by_cases bad : ∃ m : ℕ, 79 ≤ m ∧ ¬liftable positiveTriangles 3 m
  · obtain ⟨m,hm,neg⟩ := bad
    exact ⟨m+1,fun n h => (two_lifts hk (Set.Subset.refl _)
      hm (show 79 ≤ n by omega) (by omega)).resolve_left neg⟩
  exact ⟨79, fun n hn => Classical.byContradiction fun neg => bad ⟨n,hn,neg⟩⟩

theorem triangular_orders (hk : halterKochPair) :
    basisOrder positiveTriangles = 3 ∧ restrictedOrder positiveTriangles = 3 ∧
      ∀ k : ℕ, fixedLaw positiveTriangles 3 k := by
  have ho := triangular_order hk
  have pass := triangles_pass hk (Set.Subset.refl _)
  have lower : (3 : ℕ∞) ≤ basisOrder positiveTriangles := by
    refine le_iInf fun t => le_iInf fun ht => ?_
    exact ENat.natCast_le_natCast.mpr (tri_minimal ht)
  have upper := restrictedOrder_le ((fixed_iff ho (show 2 ≤ 4 by decide)).mpr (pass 4))
  have le := ordinary_le_restricted positiveTriangles
  exact ⟨le_antisymm (le.trans upper) lower,le_antisymm upper (lower.trans le),pass⟩

end
end Erdos338.Overlap
