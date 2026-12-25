import Rows
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorial.Basic

/-!
The quantifiers in the modular criterion are finite: once a bounded
profile of the input is given, there is no target-by-target test.
-/

namespace Erdos338
open Filter

def Allows (A : Set ℕ) (h M r : ℕ) := ∃ t, Hits A h t ∧ t % M = r

/-- A common modulus independent of the chosen row list. -/
def Periods (U : Set ℕ) (h M : ℕ) :=
  ∀ vs : List (Set ℕ), vs.length = h → (∀ V ∈ vs, U ⊆ V) →
    ∀ t ∈ rowSum vs, ∀ᶠ n in atTop, n % M = t % M → n ∈ rowSum vs

theorem finite_law {A D : Set ℕ} {h M : ℕ} (hD : Stable A h D) (hz : 0 ∉ D)
    (hM : 0 < M) (hp : Periods (free A D) h M) :
    ∀ᶠ n in atTop, Hits A h n ↔ Allows A h M (n % M) := by
  have hall : ∀ᶠ n in atTop, ∀ r ∈ Finset.range M,
      Allows A h M r → n % M = r → Hits A h n := by
    refine (eventually_all_finset _).2 ?_
    intro r _
    by_cases h : Allows A h M r
    · obtain ⟨t, ht, hr⟩ := h
      obtain ⟨vs, hv, hu, hm, hs⟩ := rows_of_hit hD hz ht
      filter_upwards [hp vs hv hu t hm] with n hn
      exact fun _ ha => hs n (hn (ha.trans hr.symm))
    · exact Eventually.of_forall fun _ ha => False.elim (h ha)
  filter_upwards [hall] with n hn
  exact ⟨fun h => ⟨n, h, rfl⟩,
    fun h => hn _ (Finset.mem_range.mpr (Nat.mod_lt n hM)) h rfl⟩

theorem eventually_iff_full {A : Set ℕ} {h M : ℕ} (hM : 0 < M)
    (hl : ∀ᶠ n in atTop, Hits A h n ↔ Allows A h M (n % M)) :
    HasRestrictedOrder A h ↔ ∀ r < M, Allows A h M r := by
  constructor
  · intro ht r hr
    obtain ⟨N, hN⟩ := eventually_atTop.mp ht
    have hu : N ≤ r + M * N := by
      have := Nat.mul_le_mul_right N hM
      omega
    refine ⟨r + M * N, hN _ hu, ?_⟩
    simp [Nat.mod_eq_of_lt hr]
  · intro hall
    unfold HasRestrictedOrder
    filter_upwards [hl] with n hn
    exact hn.mpr (hall _ (Nat.mod_lt n hM))

theorem equality_by_residues {A : Set ℕ} {h M : ℕ}
    (ho : HasOrder A h) (hmin : ∀ t, HasOrder A t → h ≤ t) (hM : 0 < M)
    (hl : ∀ᶠ n in atTop, Hits A h n ↔ Allows A h M (n % M)) :
    restrictedOrder A = basisOrder A ↔ ∀ r < M, Allows A h M r := by
  rw [← eventually_iff_full hM hl]
  refine ⟨fun he => attained_restricted (he.le.trans (basisOrder_le ho)), ?_⟩
  intro hr
  refine le_antisymm ((restrictedOrder_le hr).trans ?_) (ordinary_le_restricted A)
  exact le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr (hmin t ht)

/-- lcm of 1 through G, including the empty lcm when G is zero. -/
def commonMod (G : ℕ) := (Finset.range G).lcm Nat.succ

theorem commonMod_dvd {g G : ℕ} (hpos : 0 < g) (hle : g ≤ G) :
    g ∣ commonMod G := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact Finset.dvd_lcm (f := Nat.succ) (Finset.mem_range.mpr (show g < G by omega))

theorem commonMod_pos (G : ℕ) : 0 < commonMod G := by
  have hf : commonMod G ∣ G.factorial := by
    apply Finset.lcm_dvd
    intro g hg
    exact Nat.dvd_factorial (Nat.succ_pos g) (Finset.mem_range.mp hg)
  exact Nat.pos_of_dvd_of_pos hf (Nat.factorial_pos G)

end Erdos338
