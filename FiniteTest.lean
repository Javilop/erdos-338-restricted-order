import Profile
import Density

/-!
Here the finite criterion and the global progression argument meet.
All uses of Kneser are explicit in the hypotheses. Both directions
of the finite sampling lemma and the Roth estimates are unconditional.
-/

namespace Erdos338
open Filter

def FullProfile (W : Finset ℕ) (h M : ℕ) : Prop :=
  ∀ r < M, ∃ t : Finset ℕ, t ⊆ W ∧ t.card ≤ h ∧ (∑ x ∈ t, x) % M = r

theorem full_iff {A : Set ℕ} {h M : ℕ} {W : Finset ℕ} (hw : Sample A h M W) :
    FullProfile W h M ↔ ∀ r < M, Allows A h M r := by
  constructor
  · intro h r hr
    obtain ⟨t, hs, hc, he⟩ := h r hr
    exact (sample_law hw r).mpr ⟨_, ⟨t, fun _ h => hs h, hc, rfl⟩, he⟩
  · intro h r hr
    obtain ⟨n, ⟨t, hs, hc, he⟩, hn⟩ := (sample_law hw r).mp (h r hr)
    exact ⟨t, fun _ h => hs _ h, hc, by rw [he, hn]⟩

/-- All fibres are sampled *before* testing residues. All relevant sets
in FullProfile are subsets of one finite set of at most hM elements. -/
theorem finite_test (K : KneserInput) {A : Set ℕ} {h : ℕ} {d : ℝ}
    (hh : 2 ≤ h) (hd : 1 < (h : ℝ) * d) (hl : Lower A d) :
    let M := commonMod (cutOff h d)
    (∃ W : Finset ℕ, W.card ≤ M * h ∧ Sample A h M W) ∧
    (∀ W : Finset ℕ, Sample A h M W →
      (HasRestrictedOrder A h ↔ FullProfile W h M)) := by
  refine ⟨sample_exists _ _ (commonMod_pos _), fun W hw => ?_⟩
  rw [full_iff hw]
  exact eventually_iff_full (commonMod_pos _) (supercritical_law K hh hd hl)

theorem finite_equality_test (K : KneserInput) {A : Set ℕ} {h : ℕ} {d : ℝ}
    (hh : 2 ≤ h) (hd : 1 < (h : ℝ) * d) (hl : Lower A d)
    (ho : HasOrder A h) (hmin : ∀ t, HasOrder A t → h ≤ t)
    {W : Finset ℕ} (hw : Sample A h (commonMod (cutOff h d)) W) :
    restrictedOrder A = basisOrder A ↔ FullProfile W h (commonMod (cutOff h d)) :=
  (supercritical_equality K hh hd hl ho hmin).trans (full_iff hw).symm

end Erdos338
