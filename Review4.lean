import FourExamples
import Three
import Cliques
open Erdos338
set_option autoImplicit false

theorem audit_four_answer :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x →
          (∀ i < m, Four.collision A h (x i)) → Four.tetrahedron A h x m) :=
  Four.eq_order

theorem audit_no_three :
    ∃ B : Set ℕ, HasOrder B 2 ∧ (∀ t, HasOrder B t → 2 ≤ t) ∧
      Four.threeTest B 2 ∧ ¬ Four.test B 2 ∧ restrictedOrder B ≠ basisOrder B :=
  Four.Sharp.sharp

theorem audit_clique_criterion : ∀ (A : Set ℕ) (h k : ℕ), HasOrder A h → 2 ≤ k →
    (HasRestrictedOrder A h ↔ Clique.criterion A h k) :=
  fun _ _ _ => Clique.equivalence
