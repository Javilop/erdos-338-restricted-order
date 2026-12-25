import Table

noncomputable section
namespace Erdos338.Hausdorff
open Finset

/-- One-sided Hausdorff variation. The column of order zero is never needed. -/
def entry (u : ℕ → ℝ) (d k : ℕ) : ℝ :=
  (d.choose k : ℝ) * ∑ l ∈ range (d-k+1),
    ((-1:ℝ)^l * (↑((d-k).choose l))) * u (k+l)

def variation (d : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ (univ : Finset (Fin (d+1))).erase 0, max (entry u d k) 0

def column (A : Finset ℕ) (h m j : ℕ) : ℝ :=
  (∑ a ∈ range (m+1), (atom a : ℝ)^j) - oddsTable A h j

theorem entry_atom (d n : ℕ) (k : Fin (d+1)) :
    entry (fun j => (atom n : ℝ)^j) d k = weight d n k := by
  unfold weight entry
  rw [bernstein_apply, sub_eq_neg_add, add_pow, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [neg_pow (atom n : ℝ), pow_add, one_pow]
  ring

theorem entry_sum {α : Type} (s : Finset α) (f : α → ℕ) (d : ℕ) (k : Fin (d+1)) :
    entry (fun j => ∑ a ∈ s, (atom (f a) : ℝ)^j) d k = ∑ a ∈ s, weight d (f a) k := by
  simp only [← entry_atom, entry, mul_sum]
  rw [sum_comm]

theorem entry_column (A : Finset ℕ) (h m d : ℕ) (k : Fin (d+1)) :
    entry (column A h m) d k =
      (∑ a ∈ range (m+1), weight d a k) - ∑ S ∈ trials A h, weight d (index S) k := by
  rw [← entry_sum (range (m+1)) (fun a => a) d k, ← entry_sum (trials A h) index d k]
  simp only [entry,column,table,mul_sub,sum_sub_distrib]

theorem upper {A : Finset ℕ} {h m d : ℕ} {E : Finset ℕ}
    (hc : range (m+1) \ E ⊆ (trials A h).image index) :
    variation d (column A h m) ≤ E.card := by
  let ζ (k : Fin (d+1)) (j : ℕ) := weight d j k
  have ha (k : Fin (d+1)) : max (entry (column A h m) d k) 0 ≤ ∑ j ∈ E, ζ k j := by
    apply max_le _ (sum_nonneg fun _ _ => nonneg)
    rw [entry_column]
    have hb : ∑ j ∈ range (m+1) \ E, ζ k j ≤ ∑ S ∈ trials A h, ζ k (index S) :=
      (sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => nonneg)).trans
        (sum_image_le_of_nonneg (fun _ _ => nonneg))
    have ht : ∑ j ∈ range (m+1) ∩ E, ζ k j ≤ ∑ j ∈ E, ζ k j :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => nonneg)
    have he := sum_sdiff (f:=ζ k) (inter_subset_left (s₁:=range (m+1)) (s₂:=E))
    rw [sdiff_inter_self_left] at he
    change (∑ j ∈ range (m+1), ζ k j) - ∑ S ∈ trials A h, ζ k (index S) ≤ _
    linarith
  unfold variation
  refine (sum_le_sum fun k _ => ha k).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans ?_
  · exact fun _ _ _ => sum_nonneg fun _ _ => nonneg
  rw [sum_comm]
  simp [ζ,total]

end Erdos338.Hausdorff
