import Bounds
import Equality
import LinearRule
import Derivative
import FixedLaw

/-! Two exact conditions. The first, in namespace Hausdorff, bounds a variation of one-variable polynomial tables;
by count_rule the bound counts the missing integers. The catalogue answer at the end uses the petal transversal test of FixedLaw.lean. -/
noncomputable section
namespace Erdos338.Hausdorff
open Finset Filter

def front (A : Set ℕ) (m : ℕ) : Finset ℕ := by
  classical
  exact (range (m+1)).filter (· ∈ A)

theorem mem_prefix {A : Set ℕ} {m a : ℕ} : a ∈ front A m ↔ a ≤ m ∧ a ∈ A := by
  simp [front]

def value (A : Set ℕ) (h m d : ℕ) := variation d (column (front A m) h m)

/-- Compute just one rational per prefix, taking the degree equal to its upper endpoint. -/
def bounded (A : Set ℕ) (h : ℕ) := ∃ K : ℕ, ∀ m : ℕ, value A h m m ≤ (K : ℝ)

/-- Allow the two sizes to grow independently and use any cofinal subsequence. -/
def recurring (A : Set ℕ) (h K : ℕ) :=
  ∀ N : ℕ, ∃ m d : ℕ, N ≤ m ∧ N ≤ d ∧ value A h m d ≤ (K : ℝ)

def misses (A : Set ℕ) (h : ℕ) : Set ℕ :=
  {n | ¬ ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧ ∑ a ∈ S, a = n}

theorem upper_prefix {A : Set ℕ} {h : ℕ} {E : Finset ℕ} (hE : misses A h ⊆ ↑E)
    (m d : ℕ) : value A h m d ≤ (E.card : ℝ) := by
  classical
  apply upper
  intro i hi
  obtain ⟨hl, hn⟩ := mem_sdiff.mp hi
  have hh : i ∉ misses A h := fun h => hn (hE h)
  simp only [misses, Set.mem_ofPred_eq, not_not] at hh
  obtain ⟨S,hs,hc,he⟩ := hh
  refine mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr ?_,hc⟩,he⟩
  intro a ha
  have hw : a ≤ ∑ j ∈ S, j := single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) ha
  rw [he] at hw
  exact mem_prefix.mpr ⟨hw.trans (Nat.le_of_lt_succ (mem_range.mp hl)), hs _ ha⟩

theorem finite_test {A : Set ℕ} {F : Finset ℕ} {h K : ℕ}
    (hr : recurring A h K) (hF : ↑F ⊆ misses A h) : F.card ≤ K := by
  by_contra! hbig
  let N := F.sup id
  have hN : ∀ j ∈ F, j ≤ N := fun j hj => le_sup (f:=id) hj
  obtain ⟨L,hL⟩ := exists_nat_gt ((2 + Real.exp 2) / gap N ^ 2)
  obtain ⟨m,d,hm,hd,hv⟩ := hr (N+L+1)
  have he : 2 + Real.exp 2 < scale d N := by
    have hh := hL.trans_le (by exact_mod_cast (show L ≤ d by omega) : (L:ℝ) ≤ d)
    exact (div_lt_iff₀ (pow_pos (gap_pos N) 2)).mp hh
  have ht : ∀ S ∈ trials (front A m) h, index S ∉ F := by
    intro S hS hs
    obtain ⟨hp,hc⟩ := mem_filter.mp hS
    exact hF hs ⟨S,fun a ha => (mem_prefix.mp (mem_powerset.mp hp ha)).2,hc,rfl⟩
  have H := lower (d:=d) (m:=m) (by omega) (by omega) hN ht
  change _ ≤ scale d N * value A h m d at H
  have hs := scale_nonneg d N
  have hcast : (K:ℝ)+1 ≤ F.card := by exact_mod_cast (show K+1 ≤ F.card by omega)
  nlinarith [mul_le_mul_of_nonneg_left hv hs, mul_le_mul_of_nonneg_right hcast hs]

/-- The least integer bounding even one cofinal family of observations is exactly
    the number of missing integers. Such a bound works for every pair of sizes. -/
theorem count_rule (A : Set ℕ) (h K : ℕ) :
    recurring A h K ↔ ∃ E : Finset ℕ, misses A h ⊆ ↑E ∧ E.card ≤ K := by
  constructor
  · intro hr
    have hf : (misses A h).Finite := by
      by_contra hn
      obtain ⟨F,hF,hc⟩ := Set.Infinite.exists_subset_card_eq hn (K+1)
      have := finite_test hr hF
      omega
    exact ⟨hf.toFinset, by simp, finite_test hr (by simp)⟩
  · rintro ⟨E,hE,hc⟩ N
    exact ⟨N,N,le_rfl,le_rfl,(upper_prefix hE N N).trans (by exact_mod_cast hc)⟩

theorem uniform (A : Set ℕ) (h : ℕ) :
    HasRestrictedOrder A h ↔ bounded A h := by
  classical
  constructor
  · intro hh
    obtain ⟨K,hK⟩ := eventually_atTop.1 hh
    have ht : misses A h ⊆ ↑(range K) := by
      intro i hi
      exact mem_range.mpr (lt_of_not_ge (fun he => hi (hK i he)))
    exact ⟨(range K).card,fun m => upper_prefix ht m m⟩
  · rintro ⟨K,hK⟩
    obtain ⟨E,hE,_⟩ := (count_rule A h K).mp (fun N => ⟨N,N,le_rfl,le_rfl,hK N⟩)
    filter_upwards [eventually_ge_atTop (E.sup id+1)] with n hn
    by_contra hbad
    have : n ≤ E.sup id := le_sup (f:=id) (show n ∈ E from hE hbad)
    omega

/-- The basis condition uses the ordinary order and a uniform bound on the positive
    variation of tables formed from individual odds. -/
def answer (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ bounded A h

theorem eq_order : ∀ A : Set ℕ, (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ answer A) := by
  classical
  intro A ho
  constructor
  · intro he
    have hh := Nat.find_spec ho
    refine ⟨Nat.find ho, hh, fun _ ht => Nat.find_min' ho ht, (uniform _ _).mp ?_⟩
    exact attained_restricted (he.le.trans (basisOrder_le hh))
  · rintro ⟨h,_,hmin,hb⟩
    refine le_antisymm ((restrictedOrder_le ((uniform _ _).mpr hb)).trans ?_)
      (ordinary_le_restricted A)
    exact le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr (hmin t ht)

end Erdos338.Hausdorff

namespace Erdos338

/-- Use the fixed-size petal transversal test with k=h+1. FixedLaw.lean
    allows any prescribed gap d, using k=h+d+1. -/
def erdos_338.variants.eq_order.answer (A : Set ℕ) : Prop :=
  Overlap.fixedAnswer 0 A

theorem erdos_338.variants.eq_order :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) →
      (restrictedOrder A = basisOrder A ↔ erdos_338.variants.eq_order.answer A) :=
  Overlap.fixed_characterization 0

end Erdos338
