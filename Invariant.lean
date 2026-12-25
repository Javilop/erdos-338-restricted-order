import Transport
import Equality

/-! A global invariance theorem, without conditions on density or finite deletions. -/
noncomputable section
namespace Erdos338.Dilations
open Finset Filter Polynomial
variable {A : Set ℕ} {h : ℕ}

/-- Only one multiplier is requested. Its initial exponent must itself occur in A. -/
def test (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ a ∈ A, 0 < a ∧ ∀ p ∈ frame A h, (X ^ a + X ^ (a+1)) * p ∈ frame A h

theorem large_shifts (hs : HasRestrictedOrder A h) : ∀ᶠ n in atTop, shift A h n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn k v _
  exact full (hN (n+k) (hn.trans (Nat.le_add_right _ _))) v

theorem large_member (hs : HasRestrictedOrder A h) (M : ℕ) : ∃ a ∈ A, M < a := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  obtain ⟨S, hA, hc, he⟩ := hN (N + h*M + 1) (by omega)
  by_contra! hsmall
  have hh : ∑ a ∈ S, a ≤ h*M := by
    calc
      _ ≤ ∑ _ ∈ S, M := sum_le_sum fun i hi => hsmall i (hA i hi)
      _ = S.card * M := by simp
      _ ≤ h * M := Nat.mul_le_mul_right _ hc
  omega

theorem contains (hs : HasRestrictedOrder A h) : test A h := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (large_shifts hs)
  obtain ⟨a, ha, he⟩ := large_member hs N
  exact ⟨a, ha, by omega, (moves a).mpr ⟨hN a he.le, hN (a+1) (by omega)⟩⟩

theorem stable (ht : test A h) : invariant A h := by
  obtain ⟨a, _, hp, hm⟩ := ht
  exact ⟨a, hp, hm⟩

theorem cutoff {d : ℕ} (hd : 0 < d)
    (ht : ∀ p ∈ frame A h, (X ^ d + X ^ (d+1)) * p ∈ frame A h) :
    ∀ n, d*d ≤ n → realized A h n := by
  obtain ⟨hs, he⟩ := (moves d).mp ht
  exact fun _ hn => shift_realized (consecutive hd hs he hn)

theorem sufficient (hi : invariant A h) : HasRestrictedOrder A h := by
  obtain ⟨d,hd,ht⟩ := hi
  exact eventually_atTop.mpr ⟨d*d, cutoff hd ht⟩

theorem test_iff (A : Set ℕ) (h : ℕ) : HasRestrictedOrder A h ↔ test A h :=
  ⟨contains, fun ht => sufficient (stable ht)⟩

def answer (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ test A h

theorem eq_order : ∀ A : Set ℕ, (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ answer A) := by
  classical
  intro A ho
  constructor
  · intro he
    have hh := Nat.find_spec ho
    refine ⟨Nat.find ho, hh, fun _ ht => Nat.find_min' ho ht, contains ?_⟩
    exact attained_restricted (he.le.trans (basisOrder_le hh))
  · rintro ⟨h,_,hmin,hb⟩
    refine le_antisymm ((restrictedOrder_le ((test_iff _ _).mpr hb)).trans ?_)
      (ordinary_le_restricted A)
    exact le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr (hmin t ht)

end Erdos338.Dilations
