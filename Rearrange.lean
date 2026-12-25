import Dilates
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort

/-! The rearrangement inequality singles out a different minimum in each row. -/
noncomputable section
namespace Erdos338.Dilations
open Finset
variable {h : ℕ}

def cost (t : Fin h → ℕ) (σ τ : Perm h) : ℕ := ∑ i, rev (τ i) * t (σ i)
def baseCost (t : Fin h → ℕ) : ℕ := ∑ i, rev i * t i

theorem row_entry (t : Fin h → ℕ) (σ τ : Perm h) :
    row (t ∘ σ) τ = 2 ^ cost t σ τ := by
  exact (Finset.prod_apply (M := fun _ : Perm h => ℚ) τ univ
    (fun i => weight i (t (σ i)))).trans
    (Finset.prod_pow_eq_pow_sum univ (fun i => rev (τ i) * t (σ i)) (2 : ℚ))

theorem level_perm (t : Fin h → ℕ) (σ : Perm h) : level (t ∘ σ) = level t :=
  Equiv.sum_comp σ (fun i => t i - h)

theorem cost_diag (t : Fin h → ℕ) (σ : Perm h) : cost t σ σ = baseCost t :=
  Equiv.sum_comp σ (fun i => rev i * t i)

theorem cost_off {t : Fin h → ℕ} (ht : StrictMono t)
    {σ τ : Perm h} (e : σ ≠ τ) : baseCost t < cost t σ τ := by
  let ρ := σ.symm.trans τ
  have ha : Antivary (@rev h) t := by
    intro i j hij
    have hh := ht.lt_iff_lt.mp hij
    unfold rev
    omega
  have hn : ¬ Antivary (rev ∘ ρ) t := by
    intro hb
    have hem : Monotone ρ := by
      intro i j hij
      rcases hij.eq_or_lt with he|hl
      · rw [he]
      have hm := hb (ht hl)
      simp only [Function.comp_apply, rev] at hm
      omega
    have he := (Equiv.Perm.monotone_iff ρ).mp hem
    apply e
    ext1 i
    have hh := congrArg (fun p : Perm h => p (σ i)) he
    simpa [ρ, Equiv.Perm.one_def] using hh.symm
  have hl := (ha.sum_mul_lt_sum_comp_perm_mul_iff (σ := ρ)).mpr hn
  change baseCost t < ∑ i, rev (ρ i) * t i at hl
  rw [← Equiv.sum_comp σ (fun i => rev (ρ i) * t i)] at hl
  simpa only [ρ, Equiv.trans_apply, Equiv.symm_apply_apply, cost] using hl

end Erdos338.Dilations
