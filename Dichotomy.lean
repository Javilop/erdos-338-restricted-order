import Alternative

/-!
For the lower density alternative, the loss can be arbitrarily small.
For the period alternative the image contains all represented residues,
including the residues of exceptional early sums.
-/
namespace Erdos338
open Filter

theorem enrich_self (K : MultiKneser)
    {A : Set ℕ} {h : ℕ} {d ε : ℝ} (hh : 2 ≤ h)
    (hd : 0 < d) (he : 0 < ε) (hl : Lower A d)
    (hlow : ¬ Lower {n | Hits A h n} ((h:ℝ)*d-ε)) :
    let M := commonMod (cutoffLoss h ε)
    ∀ᶠ n in atTop, Hits A h n ↔ Allows A h M (n % M) := by
  obtain ⟨W, _, hw, hall⟩ := finite_enrichment K A hh hd he
  rcases hall A (Set.Subset.refl _) hl with hsmall | hper
  · rw [Set.union_eq_self_of_subset_right hw] at hsmall
    exact False.elim (hlow hsmall)
  filter_upwards [hper] with n hn
  exact hn.2

/-- Kneser alternative for sums of at most h distinct summands. -/
theorem restricted_dichotomy (K : MultiKneser)
    {A : Set ℕ} {h : ℕ} {d : ℝ} (hh : 2 ≤ h)
    (hd : 0 < d) (hl : Lower A d) :
    Lower {n | Hits A h n} ((h:ℝ)*d) ∨
    ∃ M : ℕ, 0 < M ∧ (∀ᶠ n in atTop, Hits A h n ↔ Allows A h M (n % M)) := by
  by_cases hx : ∀ ε : ℝ, 0 < ε → Lower {n | Hits A h n} ((h:ℝ)*d-ε)
  · left
    intro ε he
    have hh' := half_pos he
    have hrow := hx _ hh' _ hh'
    rw [show (h:ℝ)*d-ε/2-ε/2 = (h:ℝ)*d-ε by ring] at hrow
    exact hrow
  · push Not at hx
    obtain ⟨ε, he, hx⟩ := hx
    exact Or.inr ⟨_, commonMod_pos _, enrich_self K hh hd he hl hx⟩

/-- The extra sample is fixed even for adversarial thinning. -/
theorem restricted_enrichment (K : MultiKneser) {A : Set ℕ} {h : ℕ}
    (ho : HasRestrictedOrder A h) {d ε : ℝ}
    (hh : 2 ≤ h) (hd : 0 < d) (he : 0 < ε) :
    ∃ W : Finset ℕ, W.card ≤ commonMod (cutoffLoss h ε)*h ∧ (↑W : Set ℕ) ⊆ A ∧
      ∀ B : Set ℕ, B ⊆ A → Lower B d →
        Lower {n | Hits (B ∪ ↑W) h n} ((h:ℝ)*d-ε) ∨
        HasRestrictedOrder (B ∪ ↑W) h := by
  obtain ⟨W, hw, hW, hall⟩ := finite_enrichment K A hh hd he
  refine ⟨W, hw, hW, fun B hb hl => ?_⟩
  rcases hall B hb hl with hsmall | hper
  · exact Or.inl hsmall
  right
  filter_upwards [hper, ho] with n hn ht
  exact hn.1.mpr ⟨n, ht, rfl⟩

end Erdos338
