import Transversal

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

open Stencil

/-- Fixed size. Only a finite set of petal symbols is excluded.
A particular family of at most 5k groups already suffices by cover_criterion. -/
def fixedLaw (A : Set ℕ) (h k : ℕ) : Prop :=
  ∃ F : Finset ℕ, ∀ T ⊆ (range (2*k+1)).powersetCard k, T.card ≤ 5*k →
    covers A h k ((2*h+1)*(2*k+1)+1) T F true

theorem fixed_forward (hr : HasRestrictedOrder A h) (k : ℕ) : fixedLaw A h k := by
  obtain ⟨N,lift⟩ := Filter.eventually_atTop.mp hr
  refine ⟨range N,?_⟩
  intro T sub _ I sz R P f act high _
  have supply : sufficient h k ≤ I.card := sz.symm ▸ Nat.le_succ _
  refine short_display sub f act (Subset.refl _) supply ?_
  intro i p
  obtain ⟨a,u⟩ := Multiset.card_pos_iff_exists_mem.mp (f.nonempty i p)
  have bound : N ≤ a := le_of_not_gt (fun z => high i p a u (mem_range.mpr z))
  exact lift _ (bound.trans (symbol_le_total (Multiset.mem_add.mpr (.inr u))))

theorem fixed_iff (ho : HasOrder A h) (hk : 2 ≤ k) :
    HasRestrictedOrder A h ↔ fixedLaw A h k := by
  refine ⟨fun hr => fixed_forward hr k,?_⟩
  rintro ⟨F,u⟩
  obtain ⟨T,sub,b,d⟩ := detector (show 0 < k by omega)
  exact cover_reverse d hk ho (u T sub b)

def fixedAnswer (d : ℕ) (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ fixedLaw A h (h+d+1)

theorem fixed_characterization (d : ℕ) (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔ fixedAnswer d A := by
  rw [characterization d A ho]
  unfold answer fixedAnswer
  apply exists_congr
  intro h
  by_cases b : HasOrder A h
  · have pc := positive_order b
    have hk : 2 ≤ h+d+1 := by omega
    rw [← (gap b hk).1,← fixed_iff b hk]
  simp [b]

end
end Erdos338.Overlap
