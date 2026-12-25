import Together

/-! The table gives a union of closed sets of the simplest possible Borel form.
    The lower-bound theorem imported in Together.lean is due to Rahim Iqbal. -/
namespace Erdos338.Hausdorff

theorem finite_open (m : ℕ) (Q : Finset ℕ → Prop) :
    IsOpen {x : ℕ → Bool | Q (front (toSet x) m)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let F := Finset.range (m+1)
  let W := {y : ℕ → Bool | ∀ k ∈ F, y k = x k}
  refine ⟨W, ?_, ?_, fun _ _ => rfl⟩
  · intro y hy
    have he : front (toSet y) m = front (toSet x) m := by
      ext k
      simp only [mem_prefix,toSet,Set.mem_ofPred_eq]
      by_cases h : k ≤ m
      · rw [hy k (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
      · simp [h]
    exact (show Q (front (toSet y) m) from he.symm ▸ (show Q (front (toSet x) m) from hx))
  · have hf : W = ⋂ k ∈ (F : Set ℕ), (fun y : ℕ → Bool => y k) ⁻¹' {x k} := by
      ext y
      simp [W]
    rw [hf]
    exact Set.Finite.isOpen_biInter F.finite_toSet fun k _ =>
      (isOpen_discrete ({x k} : Set Bool)).preimage (continuous_apply k)

theorem closed_stage (h m K : ℕ) :
    IsClosed {x : ℕ → Bool | value (toSet x) h m m ≤ (K : ℝ)} := by
  rw [← isOpen_compl_iff]
  exact finite_open m (fun F => ¬ variation m (column F h m) ≤ (K : ℝ))

theorem closed_bound (h K : ℕ) :
    IsClosed {x : ℕ → Bool | ∀ m : ℕ, value (toSet x) h m m ≤ (K : ℝ)} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun m => closed_stage h m K

theorem sharp_Borel (h : ℕ) (hh : 2 ≤ h) :
    let X := {x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)}
    let E := {A : X | bounded (toSet A.1) h}
    (∃ C : ℕ → Set X, (∀ K, IsClosed (C K)) ∧ E = ⋃ K, C K) ∧ ¬ IsGδ E := by
  intro X E
  refine ⟨?_,not_Gdelta h hh⟩
  refine ⟨fun K => {x : X | ∀ m, value (toSet x.1) h m m ≤ (K:ℝ)}, ?_, ?_⟩
  · exact fun K => (closed_bound h K).preimage continuous_subtype_val
  · ext x
    simp [E,bounded]
end Erdos338.Hausdorff
