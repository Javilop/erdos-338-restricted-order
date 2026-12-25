import Erdos338
import Decision

/-! The previous two answers are due to Chen, Yang and Zhao and to Iqbal.
    We use Iqbal's definitions and proof terms verbatim. -/

namespace Erdos338
open Filter

/-- All three questions over the very same ordinary and restricted orders. -/
theorem three_questions :
    (∀ A : Set ℕ, (∃ h, HasOrder A h) →
      ((∃ t, HasRestrictedOrder A t) ↔ erdos_338.answer A)) ∧
    (∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h →
      (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h)) ∧
    (∀ A : Set ℕ, (∃ h, HasOrder A h) →
      (restrictedOrder A = basisOrder A ↔ erdos_338.variants.eq_order.answer A)) :=
  ⟨erdos_338, erdos_338.variants.bounded_by_order, erdos_338.variants.eq_order⟩

namespace Hausdorff

/-- One arity can be chosen uniformly in the input basis once its ordinary
    order is bounded, and gives a table criterion for local completeness. -/
theorem uniform_local :
    ∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h →
      (erdos_338.answer A ↔ bounded A (f h)) := by
  obtain ⟨f,hf⟩ := three_questions.2.1
  refine ⟨f,fun A h ha => ?_⟩
  rw [← uniform, ← three_questions.1 A ⟨h,ha⟩]
  exact ⟨hf A h ha,fun hr => ⟨_,hr⟩⟩

/-- At fixed exact ordinary order the condition reduces to boundedness itself. -/
theorem at_exact_order {h : ℕ} {A : Set ℕ} (hh : basisOrder A = (h : ℕ∞)) :
    restrictedOrder A = basisOrder A ↔ bounded A h := by
  rw [← uniform]
  refine ⟨fun he => attained_restricted (he.le.trans hh.le), ?_⟩
  exact fun hr => le_antisymm ((restrictedOrder_le hr).trans hh.ge) (ordinary_le_restricted _)

theorem not_Gdelta (h : ℕ) (hh : 2 ≤ h) :
    ¬ IsGδ {A : {x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)} |
      bounded (toSet A.1) h} := by
  simp_rw [← fun A : {x : ℕ → Bool // basisOrder (toSet x) = (h : ℕ∞)} =>
    at_exact_order A.2]
  exact eq_order_not_isGδ h hh

end Hausdorff
end Erdos338
