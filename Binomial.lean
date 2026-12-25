import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic.Linarith

/-! Positive Hausdorff variation. The binomial approximation isolates a finite
set of atoms, using only the first moment of all the competing atoms. -/
noncomputable section
open scoped unitInterval
open Finset
namespace Erdos338.Hausdorff

def atom (n : ℕ) : I :=
  ⟨(1 / 2 : ℝ) ^ n, pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩

@[simp] theorem atom_coe (n : ℕ) : (atom n : ℝ) = (1/2:ℝ) ^ n := rfl
theorem pos (n : ℕ) : 0 < (atom n : ℝ) := by simp only [atom_coe]; positivity

theorem mono {i j : ℕ} (h : i ≤ j) : (atom j : ℝ) ≤ atom i := by
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem half {i j : ℕ} (h : i < j) : 2 * (atom j : ℝ) ≤ atom i := by
  have hh := mono (Nat.succ_le_of_lt h)
  simp only [atom_coe, pow_succ] at hh ⊢
  linarith

def gap (N : ℕ) : ℝ := (atom N : ℝ) / 4

theorem gap_pos (N : ℕ) : 0 < gap N := div_pos (pos _) (by norm_num)

theorem separated {N i j : ℕ} (hi : i ≤ N) (hne : j ≠ i) :
    2 * gap N ≤ |(atom i : ℝ) - atom j| := by
  unfold gap
  have hh := mono hi
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := half h
    linarith [neg_le_abs ((atom i : ℝ) - atom j),pos i]
  · have := half h
    linarith [le_abs_self ((atom i : ℝ) - atom j)]

def weight (d n : ℕ) (k : Fin (d+1)) : ℝ := bernstein d k (atom n)

theorem nonneg {d n : ℕ} {k : Fin (d+1)} : 0 ≤ weight d n k := bernstein_nonneg

theorem total (d n : ℕ) : ∑ k, weight d n k = 1 := bernstein.probability d (atom n)

def cells (d N : ℕ) (F : Finset ℕ) : Finset (Fin (d+1)) := by
  classical
  exact univ.filter fun k => ∃ j ∈ F, |(atom j : ℝ) - bernstein.z k| < gap N

theorem cell_pos {d N : ℕ} {F : Finset ℕ} (hF : ∀ j ∈ F, j ≤ N)
    {k : Fin (d+1)} (hk : k ∈ cells d N F) : k ≠ 0 := by
  rcases (mem_filter.mp hk).2 with ⟨j,hj,h⟩
  rintro rfl
  simp only [bernstein.z_zero, show ((0 : I) : ℝ) = 0 from rfl, sub_zero, abs_of_pos (pos j), gap] at h
  linarith [mono (hF j hj),pos j]

def scale (d N : ℕ) : ℝ := d * gap N ^ 2

theorem scale_nonneg (d N : ℕ) : 0 ≤ scale d N := by unfold scale; positivity

theorem leakage {d N n : ℕ} (hd : 0 < d) {s : Finset (Fin (d+1))}
    (hs : ∀ k ∈ s, gap N ≤ |(atom n : ℝ) - bernstein.z k|) :
    scale d N * (∑ k ∈ s, weight d n k) ≤ (atom n : ℝ) := by
  let v (k : Fin (d+1)) := ((atom n : ℝ) - bernstein.z k)^2 * weight d n k
  have hh : gap N ^ 2 * (∑ k ∈ s, weight d n k) ≤ ∑ k, v k := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (g:=v) ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ s) ?_)
    · intro k hk
      apply mul_le_mul_of_nonneg_right _ nonneg
      simpa only [sq_abs] using pow_le_pow_left₀ (gap_pos N).le (hs k hk) 2
    · exact fun k _ _ => mul_nonneg (sq_nonneg _) nonneg
  have hv : ∑ k, v k = (atom n : ℝ) * (1 - atom n) / d := bernstein.variance hd.ne' _
  rw [hv] at hh
  unfold scale
  rw [mul_assoc, mul_comm (d:ℝ)]
  apply le_trans ((le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mp hh)
  nlinarith [sq_nonneg (atom n : ℝ)]

theorem kept {d N n : ℕ} (hd : 0 < d) {F : Finset ℕ} (hn : n ∈ F) :
    scale d N - (atom n : ℝ) ≤ scale d N * ∑ k ∈ cells d N F, weight d n k := by
  classical
  have ht := leakage (n:=n) (N:=N) hd (s:=(cells d N F)ᶜ) <| by
    intro k hk
    exact le_of_not_gt fun h => (mem_compl.mp hk) (mem_filter.mpr ⟨mem_univ _, n,hn,h⟩)
  have he := sum_add_sum_compl (cells d N F) (weight d n)
  rw [total] at he
  rw [show (∑ k ∈ (cells d N F)ᶜ, weight d n k) =
    1 - ∑ k ∈ cells d N F, weight d n k by linarith] at ht
  linarith

theorem intrusion {d N n : ℕ} (hd : 0 < d) {F : Finset ℕ}
    (hF : ∀ j ∈ F, j ≤ N) (hn : n ∉ F) :
    scale d N * (∑ k ∈ cells d N F, weight d n k) ≤ (atom n : ℝ) := by
  refine leakage hd ?_
  intro k hk
  rcases (mem_filter.mp hk).2 with ⟨j,hj,h⟩
  have hsep := separated (hF j hj) (show n ≠ j from fun he => hn (he.symm ▸ hj))
  have ha := abs_sub_le (atom j : ℝ) (bernstein.z k : ℝ) (atom n)
  rw [abs_sub_comm (bernstein.z k : ℝ) (atom n : ℝ)] at ha
  linarith

end Erdos338.Hausdorff
