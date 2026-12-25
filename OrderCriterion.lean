import ExactOverlap
import Realization
import Equality

namespace Erdos338.Overlap
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {A : Set ℕ} {h k : ℕ} {R : Multiset ℕ} {P Y : ℕ → Multiset ℕ}
    {I J : Finset ℕ}

theorem positive_order (ho : HasOrder A h) : 0 < h := by
  obtain ⟨n,nd⟩ := Filter.eventually_atTop.mp ho
  obtain ⟨m,_,b,s⟩ := nd (n+1) (by omega)
  by_contra! e
  have t : m = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [t,Multiset.sum_zero] at s
  omega

/-- A fixed positive tolerance suffices. It upgrades to simultaneous matching
    of all the groups with zero slot deficit. -/
theorem gap (ho : HasOrder A h) (hk : 2 ≤ k) :
    (HasRestrictedOrder A h ↔ reaches A h k) ∧ (reaches A h k ↔ perfect A h k) := by
  have p := positive_order ho
  exact ⟨⟨fun r => perfect_reaches (full_overlap r p k),from_overlap hk ho⟩,
    ⟨fun r => full_overlap (from_overlap hk ho r) p k,perfect_reaches⟩⟩

theorem at_least_order (ho : HasOrder A h) (least : ∀ t, HasOrder A t → h ≤ t)
    (hk : 2 ≤ k) : restrictedOrder A = basisOrder A ↔ reaches A h k := by
  rw [← (gap ho hk).1]
  constructor
  · intro eq
    exact attained_restricted (eq.le.trans (basisOrder_le ho))
  · intro hr
    refine le_antisymm ((restrictedOrder_le hr).trans ?_) (ordinary_le_restricted _)
    exact le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr (least t ht)

/-- Leave an arbitrary interval [h,h+d] of primitive orders unused. -/
def answer (d : ℕ) (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ reaches A h (h+d+1)

theorem characterization (d : ℕ) (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔ answer d A := by
  constructor
  · intro eq
    have e := Nat.find_spec ho
    have b : ∀ t, HasOrder A t → Nat.find ho ≤ t := fun _ h' => Nat.find_min' ho h'
    have p := positive_order e
    exact ⟨Nat.find ho,e,b,(at_least_order e b (by omega)).mp eq⟩
  · rintro ⟨h,hh,le,w⟩
    have p := positive_order hh
    exact (at_least_order hh le (by omega)).mpr w

end
end Erdos338.Overlap
