import Binomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Field.GeomSum

noncomputable section
namespace Erdos338.Hausdorff
open Finset Polynomial

/-- Only the success count is recorded in this polynomial. The odds for a are 2^(-aj). -/
def flips (A : Finset ℕ) (j : ℕ) : ℝ[X] :=
  ∏ a ∈ A, (1 + C ((atom a : ℝ)^j) * X)

def oddsTable (A : Finset ℕ) (h j : ℕ) : ℝ :=
  ∑ r ∈ range (h+1), (flips A j).coeff r

def trials (A : Finset ℕ) (h : ℕ) : Finset (Finset ℕ) :=
  A.powerset.filter fun S => S.card ≤ h

def index (S : Finset ℕ) := ∑ a ∈ S, a

theorem fold_atom (S : Finset ℕ) :
    ∏ a ∈ S, (atom a : ℝ) = atom (index S) := by
  exact Finset.prod_pow_eq_pow_sum S (fun a => a) (1/2 : ℝ)

theorem expansion (A : Finset ℕ) (j : ℕ) :
    flips A j = ∑ S ∈ A.powerset, C ((atom (index S) : ℝ)^j) * X^S.card := by
  unfold flips
  rw [prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, prod_pow, fold_atom]

theorem table (A : Finset ℕ) (h j : ℕ) :
    oddsTable A h j = ∑ S ∈ trials A h, (atom (index S) : ℝ)^j := by
  unfold oddsTable trials
  simp only [expansion,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  simp

theorem total_first (A : Finset ℕ) : ∑ a ∈ A, (atom a : ℝ) ≤ 2 := by
  let m := A.sup id + 1
  have ha : A ⊆ range m := by
    intro a h
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) h))
  refine (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => (pos i).le)).trans ?_
  simp only [atom_coe]
  linarith [geom_sum_mul (1/2:ℝ) m, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m]

theorem trial_bound (A : Finset ℕ) (h : ℕ) :
    ∑ S ∈ trials A h, (atom (index S) : ℝ) ≤ Real.exp 2 := by
  have ha : trials A h ⊆ A.powerset := filter_subset _ _
  refine (sum_le_sum_of_subset_of_nonneg ha (fun S _ _ => (pos (index S)).le)).trans ?_
  calc
    _ = ∏ a ∈ A, (1 + (atom a : ℝ)) := by
      rw [prod_one_add]
      exact sum_congr rfl fun S _ => (fold_atom S).symm
    _ ≤ ∏ a ∈ A, Real.exp (atom a) :=
      prod_le_prod₀ (fun a _ => add_nonneg zero_le_one (pos a).le)
        (fun a _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ ≤ Real.exp 2 := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (total_first A)

end Erdos338.Hausdorff
