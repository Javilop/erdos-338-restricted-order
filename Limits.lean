import Decision

/-! Precision of the positive variation statistic at independently chosen prefix
    lengths m and difference orders d. -/
noncomputable section
namespace Erdos338.Hausdorff
open Filter Finset

/-- A finite collection of missing values forces a simultaneous lower bound at
    every sufficiently large prefix and resolution. -/
theorem witness_bound {A : Set ℕ} {h : ℕ} {F : Finset ℕ}
    (hF : ↑F ⊆ misses A h) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℕ, ∀ m d : ℕ, B ≤ m → B ≤ d → (F.card : ℝ) - ε < value A h m d := by
  let N := F.sup id
  have hN : ∀ j ∈ F, j ≤ N := fun j hj => le_sup (f:=id) hj
  obtain ⟨L,hL⟩ := exists_nat_gt ((2 + Real.exp 2) / (gap N ^ 2 * ε))
  refine ⟨N+L+1, fun m d hm hd => ?_⟩
  have h1 : 2 + Real.exp 2 < scale d N * ε := by
    have hh := hL.trans_le (by exact_mod_cast (show L ≤ d by omega) : (L:ℝ) ≤ d)
    unfold scale
    rw [mul_assoc]
    exact (div_lt_iff₀ (mul_pos (pow_pos (gap_pos N) 2) he)).mp hh
  have ht : ∀ S ∈ trials (front A m) h, index S ∉ F := by
    intro S hS hs
    obtain ⟨hp,hc⟩ := mem_filter.mp hS
    exact hF hs ⟨S,fun a ha => (mem_prefix.mp (mem_powerset.mp hp ha)).2,hc,rfl⟩
  have H := lower (d:=d) (m:=m) (by omega) (by omega) hN ht
  change _ ≤ scale d N * value A h m d at H
  exact lt_of_mul_lt_mul_left (by nlinarith) (scale_nonneg d N)

theorem finite_limit {A : Set ℕ} {h : ℕ} (H : (misses A h).Finite)
    {p q : ℕ → ℕ} (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => value A h (p n) (q n)) atTop (nhds (H.toFinset.card : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨B,hB⟩ := witness_bound (F:=H.toFinset) (h:=h) (A:=A) (by simp) he
  filter_upwards [hp.eventually (eventually_ge_atTop B),
    hq.eventually (eventually_ge_atTop B)] with n hn hm
  have hi := upper_prefix (E:=H.toFinset) (h:=h) (A:=A) (by simp) (p n) (q n)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hB (p n) (q n) hn hm]

theorem infinite_limit {A : Set ℕ} {h : ℕ} (H : (misses A h).Infinite)
    {p q : ℕ → ℕ} (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => value A h (p n) (q n)) atTop atTop := by
  refine tendsto_atTop.2 fun z => ?_
  obtain ⟨K,hK⟩ := exists_nat_gt (z+1)
  obtain ⟨F,hF,hc⟩ := H.exists_subset_card_eq K
  obtain ⟨B,hB⟩ := witness_bound hF (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hp.eventually (eventually_ge_atTop B),
    hq.eventually (eventually_ge_atTop B)] with n hn hm
  have hh := hB (p n) (q n) hn hm
  rw [hc] at hh
  linarith

end Erdos338.Hausdorff
