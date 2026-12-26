import BudgetStrict
import ExplicitBasis
import FCGraph

open Erdos338 Erdos338.Rank
open scoped Classical
set_option autoImplicit false

theorem audit_boolean_impossible :
    ∀ (n : ℕ) (P : Finset (Fin n) → Prop) (F : Fin n → Set Tape), (∀ i, Fsigma (F i)) →
      ∃ x : Tape, (∃ h, HasOrder (toSet x) h) ∧
        ¬ (restrictedOrder (toSet x) = basisOrder (toSet x) ↔
            P (Finset.univ.filter fun i => x ∈ F i)) :=
  fun _ P F h => Diagonal.no_boolean P F h

theorem audit_both_parities :
    ∀ (n : ℕ) (F : Fin n → Set Tape), (∀ i, Fsigma (F i)) → ∀ b : Bool,
      ∃ x : Tape, (∃ h, HasOrder (toSet x) h) ∧
        ¬ (restrictedOrder (toSet x) = basisOrder (toSet x) ↔
          x ∈ (if b then (Diagonal.finiteDifference F)ᶜ else Diagonal.finiteDifference F)) :=
  fun _ F hf b => Diagonal.finite_and_dual F hf b

theorem audit_strict_successor :
    ∀ n : ℕ, (∀ A, Diagonal.D n A → Diagonal.D (n+1) A ∧ Diagonal.D (n+1) Aᶜ) ∧
      ∃ B, Diagonal.D (n+1) B ∧ ¬ Diagonal.D n B ∧ ¬ Diagonal.D n Bᶜ :=
  Diagonal.strict_successor

theorem audit_limit_polarity :
    DifferenceOmega equalOrder ∧ ¬ DifferenceOmega equalOrderᶜ ∧
    ∀ n : ℕ, ¬ Diagonal.D n equalOrder ∧ ¬ Diagonal.D n equalOrderᶜ :=
  Diagonal.strict_limit

theorem audit_sharp_budget :
    ∀ h : ℕ, 2 ≤ h →
    Diagonal.D (2*h-3) (boundedEqual h) ∧ ¬ Diagonal.D (2*h-3) (boundedEqual h)ᶜ :=
  fun _ => Diagonal.bounded_strict

theorem audit_explicit_interval_basis :
    let A : Set ℕ := {n | 0<n ∧ ∀ j : ℕ, n ≤ 8^(j+1) ∨ 2*8^(j+1)<n}
    basisOrder A = 2 ∧ restrictedOrder A = 3 ∧
    (∀ i : ℕ, 2*8^(i+1) ∉ resSumset A 2) ∧
    (∀ x : ℕ → ℕ, StrictMono x → (∀ i < 6, 0<x i) → Four.triangle A 2 x 6) ∧
    Four.threeTest A 2 ∧ ¬ Four.test A 2 :=
  Four.Sharp.explicit_counterexample.2

theorem audit_fc_graph :
    ∀ A : Set ℕ, (∃ h, CrossRead338.HasOrder A h) →
    (CrossRead338.restrictedOrder A = CrossRead338.basisOrder A ↔
      CrossRead338.erdos_338.variants.eq_order.answer A) :=
  CrossRead338.erdos_338.variants.eq_order
