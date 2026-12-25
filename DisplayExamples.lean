import FixedLaw
import StencilScales
import ScaleFamilies

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

open Stencil Scales
variable {T : Finset (Finset ℕ)}

theorem fixed_patterns (law : fixedLaw A h k) (s : T ⊆ (range (2*k+1)).powersetCard k)
    (b : T.card ≤ 5*k) : infinite_test A h k T := by
  obtain ⟨F,u⟩ := law
  intro R P f act
  obtain ⟨I,card,dist,out⟩ := f.sample F ((2*h+1)*(2*k+1)+1)
  obtain ⟨Y,φ,d⟩ := u T s b I card R P (f.mono (Set.subset_univ _))
    (fun i _ => act i) out (fun _ => dist)
  exact ⟨Y,φ,d.rows,d.marked,d.size,fun _ _ _ _ => Set.mem_univ _,d.inj,d.high,d.sums⟩

/-- Only the scale input and the combinatorics of the test are used here. -/
theorem square_fails (pos : 0 < k) :
    ¬ fixedLaw {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k := by
  obtain ⟨T,sub,b,d⟩ := detector pos
  exact fun g => square_pattern d (fixed_patterns g sub b)

theorem aligned_fails (ok : Aligned A) (ho : HasOrder A 4) (pos : 0 < k) :
    ¬ fixedLaw A 4 k := by
  obtain ⟨T,sub,b,d⟩ := detector pos
  exact fun g => aligned_pattern ok ho d (fixed_patterns g sub b)

theorem shifted_fails {b : ℕ} (lo : shifted b ⊆ A) (ok : Aligned A) :
    HasOrder A 4 ∧ (∀ t, HasOrder A t → 4 ≤ t) ∧ ∀ k : ℕ, 0 < k → ¬ fixedLaw A 4 k :=
  ⟨shifted_order lo,fun _ => least_four ok,fun _ => aligned_fails ok (shifted_order lo)⟩

end
end Erdos338.Overlap
