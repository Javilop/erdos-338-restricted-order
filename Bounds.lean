import Transform

noncomputable section
namespace Erdos338.Hausdorff
open Finset

theorem lower {A : Finset ℕ} {h m d N : ℕ} {F : Finset ℕ} (hd : 0 < d)
    (hN : N ≤ m) (hF : ∀ j ∈ F, j ≤ N) (hm : ∀ S ∈ trials A h, index S ∉ F) :
    (F.card : ℝ) * scale d N - (2 + Real.exp 2) ≤ scale d N * variation d (column A h m) := by
  let G := cells d N F
  let z (j : ℕ) := ∑ k ∈ G, weight d j k
  have hc : G ⊆ (univ : Finset (Fin (d+1))).erase 0 := by
    intro k hk
    exact mem_erase.mpr ⟨cell_pos hF hk,mem_univ _⟩
  have h1 : (F.card : ℝ) * scale d N - 2 ≤ scale d N * ∑ a ∈ range (m+1), z a := by
    have q := sum_le_sum (s:=F) (fun j hj => kept (N:=N) hd hj)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at q
    refine le_trans (sub_le_sub_left (total_first F) _) (q.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (scale_nonneg d N)
    have hh : F ⊆ range (m+1) :=
      fun j hj => mem_range.mpr (Nat.lt_succ_of_le ((hF j hj).trans hN))
    exact sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => sum_nonneg fun _ _ => nonneg
  have h2 : scale d N * (∑ S ∈ trials A h, z (index S)) ≤ Real.exp 2 := by
    rw [mul_sum]
    exact (sum_le_sum (fun S hS => intrusion hd hF (hm S hS))).trans (trial_bound A h)

  have h3 : (∑ a ∈ range (m+1), z a) - ∑ S ∈ trials A h, z (index S) ≤
      variation d (column A h m) := by
    calc
      _ = ∑ k ∈ G, entry (column A h m) d k := by
        simp only [entry_column, sum_sub_distrib,z]
        congr 1 <;> rw [sum_comm]
      _ ≤ ∑ k ∈ G, max (entry (column A h m) d k) 0 :=
        sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hc fun _ _ _ => le_max_right _ _
  apply le_trans _ (mul_le_mul_of_nonneg_left h3 (scale_nonneg d N))
  rw [mul_sub]
  linarith

end Erdos338.Hausdorff
