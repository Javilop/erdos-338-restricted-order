import Enrich

/-! A restricted counterpart of the finite enrichment theorem of Xu and Chen.
Only the ordinary Kneser theorem is an external assumption. -/
namespace Erdos338
open Filter

theorem enrich_alternative (K : MultiKneser)
    {A V : Set ℕ} {h : ℕ} {d ε : ℝ} (hh : 2 ≤ h)
    (hd : 0 < d) (he : 0 < ε) (hl : Lower V d)
    {W : Finset ℕ} (hw : Sample A h (commonMod (cutoffLoss h ε)) W)
    :
    let M := commonMod (cutoffLoss h ε)
    Lower (mixed V h W) ((h:ℝ)*d-ε) ∨
    (∀ᶠ n in atTop, Allows A h M (n % M) → n ∈ mixed V h W) := by
  let M := commonMod (cutoffLoss h ε)
  have hz : 0 ∉ Low V h := fun h0 => (Nat.lt_irrefl 0) h0.2.1
  have hU : 0 ∈ free V (Low V h) := ⟨Set.mem_insert _ _, hz⟩
  have hu := lower_after_removal hh hl (Set.Subset.refl (Low V h))
  by_cases hdense : Lower (mixed V h W) ((h:ℝ)*d-ε)
  · exact Or.inl hdense
  right
  have single : ∀ r ∈ Finset.range M, ∀ᶠ n in atTop,
      Allows A h M r → n % M = r → n ∈ mixed V h W := by
    intro r _
    by_cases hal : Allows A h M r
    · obtain ⟨t, ht, hr⟩ := (sample_law hw r).mp hal
      obtain ⟨vs, hv, hf, hm, hs⟩ := enrich_hit (A:=V) ht
      have hvs : ∀ X ∈ vs, 0 ∈ X ∧ Lower X d :=
        fun X hx => ⟨hf X hx hU, hu.mono (hf X hx)⟩
      rcases K vs d (by rwa [hv]) hd hvs with ha | ⟨g, hg, ha, hp⟩
      · rw [hv] at ha
        exact False.elim (hdense (lowbound_mono (ha.mono hs) (by linarith)))
      rw [hv] at ha
      have loss : ε < ((h:ℝ)-1)/g := by
        by_contra! hsmall
        exact hdense (lowbound_mono (ha.mono hs) (by linarith))
      have hle : g ≤ cutoffLoss h ε := by
        apply Nat.le_floor
        rw [le_div_iff₀ he, mul_comm]
        exact ((lt_div_iff₀ (by exact_mod_cast hg : (0:ℝ) < g)).mp loss).le
      have hdiv := commonMod_dvd hg hle
      filter_upwards [hp t hm] with n hn
      intro _ hn'
      exact hs (hn (Nat.ModEq.of_dvd hdiv (hn'.trans hr.symm)))
    · exact Eventually.of_forall fun _ ha => False.elim (hal ha)
  filter_upwards [(eventually_all_finset (Finset.range M)).mpr single] with n hn
  exact fun ha => hn _ (Finset.mem_range.mpr (Nat.mod_lt n (commonMod_pos _))) ha rfl

theorem Hits.mono {A V : Set ℕ} {h n : ℕ} (ha : V ⊆ A) (hv : Hits V h n) :
    Hits A h n := by
  obtain ⟨s, hs, hc, he⟩ := hv
  exact ⟨s, fun x hx => ha (hs x hx), hc, he⟩

/-- The same W works for all B ⊆ A of lower density at least d.
No assumption that A is an ordinary basis is needed. -/
theorem finite_enrichment (K : MultiKneser)
    (A : Set ℕ) {h : ℕ} {d ε : ℝ} (hh : 2 ≤ h)
    (hd : 0 < d) (he : 0 < ε) :
    let M := commonMod (cutoffLoss h ε)
    ∃ W : Finset ℕ, W.card ≤ M*h ∧ (↑W : Set ℕ) ⊆ A ∧
      ∀ B : Set ℕ, B ⊆ A → Lower B d →
        Lower {n | Hits (B ∪ ↑W) h n} ((h:ℝ)*d-ε) ∨
        (∀ᶠ n in atTop, (Hits (B ∪ ↑W) h n ↔ Allows A h M (n % M)) ∧
          (Hits A h n ↔ Allows A h M (n % M))) := by
  let M := commonMod (cutoffLoss h ε)
  obtain ⟨W, hw, hW⟩ := sample_exists A h (show 0 < M from commonMod_pos _)
  have hsub : (↑W : Set ℕ) ⊆ A := fun _ hx => hW.1 _ hx
  refine ⟨W, hw, hsub, fun B hb hl => ?_⟩
  have hinc : (↑W : Set ℕ) ⊆ B ∪ (↑W : Set ℕ) := Set.subset_union_right
  have hV : B ∪ (↑W : Set ℕ) ⊆ A := Set.union_subset hb hsub
  have hmix : mixed (B ∪ ↑W) h W ⊆ {n | Hits (B ∪ ↑W) h n} :=
    rows_in_mix (fun _ hx => hinc hx)
  rcases enrich_alternative K hh hd he (hl.mono Set.subset_union_left) hW with ha | ha
  · exact Or.inl (ha.mono hmix)
  right
  filter_upwards [ha] with n hn
  exact ⟨⟨fun h => ⟨n, Hits.mono hV h, rfl⟩, fun h => hmix (hn h)⟩,
    ⟨fun h => ⟨n, h, rfl⟩, fun h => Hits.mono hV (hmix (hn h))⟩⟩

end Erdos338
