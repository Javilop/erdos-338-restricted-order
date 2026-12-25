import Sparse
import Mathlib.Algebra.Order.Floor.Ring

/-!
The one explicitly named input in this file is the classical density theorem
of Kneser, in the supercritical case, with a proper periodic support if the
sumset is not cofinite. See Nathanson (1990), p. 397.
-/
namespace Erdos338
open Filter

/-- Kneser in the case where the sum of the lower bounds exceeds one.
The period and the support can depend on all the rows. The last inequality
is the density estimate after multiplication by g. -/
def KneserInput : Prop :=
  ∀ (vs : List (Set ℕ)) (d : ℝ), 2 ≤ vs.length → 1 < (vs.length : ℝ) * d →
    (∀ V ∈ vs, 0 ∈ V ∧ Lower V d) →
    (∀ᶠ n in atTop, n ∈ rowSum vs) ∨
    ∃ (g : ℕ) (C : Finset ℕ), 0 < g ∧ C.card < g ∧
      (∀ t ∈ rowSum vs, t % g ∈ C) ∧
      (∀ᶠ n in atTop, n % g ∈ C → n ∈ rowSum vs) ∧
      (vs.length : ℝ) * d * g ≤ (C.card : ℝ) + vs.length - 1

noncomputable def cutOff (h : ℕ) (d : ℝ) : ℕ :=
  ⌊((h : ℝ) - 2) / ((h : ℝ) * d - 1)⌋₊

theorem period_bound {h g c : ℕ} {d : ℝ} (hd : 1 < (h : ℝ) * d)
    (hlt : c < g) (hk : (h : ℝ) * d * g ≤ (c : ℝ) + h - 1) : g ≤ cutOff h d := by
  have hg : (c : ℝ) + 1 ≤ g := by exact_mod_cast hlt
  apply Nat.le_floor
  rw [le_div_iff₀ (sub_pos.mpr hd)]
  linarith

theorem periods_of_density (K : KneserInput)
    {U : Set ℕ} {h : ℕ} {d : ℝ} (hh : 2 ≤ h) (hd : 1 < (h : ℝ) * d)
    (hu : 0 ∈ U) (hl : Lower U d) : Periods U h (commonMod (cutOff h d)) := by
  intro vs hv hU t ht
  have hvs : ∀ V ∈ vs, 0 ∈ V ∧ Lower V d :=
    fun V hv => ⟨hU V hv hu, hl.mono (hU V hv)⟩
  rcases K vs d (by rwa [hv]) (by rwa [hv]) hvs with ha | ⟨g, C, hg, hc, hmem, hin, hk⟩
  · filter_upwards [ha] with n hn
    exact fun _ => hn
  · rw [hv] at hk
    have hdiv := commonMod_dvd hg (period_bound hd hc hk)
    filter_upwards [hin] with n hn
    intro he
    have step : n % g = t % g := Nat.ModEq.of_dvd hdiv he
    exact hn (step.symm ▸ hmem t ht)

/-- Conditional on classical Kneser only. Roth is proved in Mathlib. -/
theorem supercritical_law (K : KneserInput)
    {A : Set ℕ} {h : ℕ} {d : ℝ}
    (hh : 2 ≤ h) (hd : 1 < (h : ℝ) * d) (hl : Lower A d) :
    let M := commonMod (cutOff h d)
    ∀ᶠ n in atTop, Hits A h n ↔ Allows A h M (n % M) := by
  have hz : 0 ∉ Low A h := fun h0 => (Nat.lt_irrefl 0) h0.2.1
  have hU : 0 ∈ free A (Low A h) := ⟨Set.mem_insert _ _, hz⟩
  exact finite_law (low_stable A h) hz (commonMod_pos _)
    (periods_of_density K hh hd hU (lower_after_removal hh hl (Set.Subset.refl _)))

theorem supercritical_equality (K : KneserInput)
    {A : Set ℕ} {h : ℕ} {d : ℝ} (hh : 2 ≤ h) (hd : 1 < (h : ℝ) * d)
    (hl : Lower A d) (ho : HasOrder A h) (hmin : ∀ t, HasOrder A t → h ≤ t) :
    let M := commonMod (cutOff h d)
    restrictedOrder A = basisOrder A ↔ ∀ r < M, Allows A h M r :=
  equality_by_residues ho hmin (commonMod_pos _) (supercritical_law K hh hd hl)

end Erdos338
