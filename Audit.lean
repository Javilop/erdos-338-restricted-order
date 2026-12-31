import LensMain
import ShiftOptimal
import PairColor
import PairHidden
import PairNoBound
import PairContrast
import ShellExamples
import BinaryComplete
import BinaryFour
import BinaryProbes
import BinaryDepth
import BinaryQueriesCount
import ReviewRanks
import Review4
import TopologyTest
import Limits
import FiniteTest
import Windows
import Dichotomy
import Compress
import ClassicalSquares
import Reverse
import Eisenstein
import Defects
import SquareAlgebra
import Dyadic
import Ambiguous
import OrderCriterion
import ScaleFamilies
import StencilBudget
import StencilLower
import StencilScales
import DisplayExamples
import TriangleOrders

/-! Audit the general condition separately from the supercritical density application. -/
open Filter Erdos338 Erdos338.Hausdorff Erdos338.Overlap Erdos338.Overlap.Scales Erdos338.Overlap.Stencil

theorem audit_differential (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A h, 0 < P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h :=
  Dilations.differential_eq A ho

theorem audit_binomial (A : Set ℕ) (h : ℕ) :
    HasRestrictedOrder A h ↔
      ∃ a ∈ A, 0 < a ∧ ∀ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+1)) * p ∈ Dilations.frame A h :=
  Dilations.test_iff A h

theorem audit_grid (A : Set ℕ) (h : ℕ) :
    HasRestrictedOrder A h ↔
      ∀ᶠ k : ℕ in atTop, 3 * 2^k < 4 * (Dilations.degrees A h (2^k)).card :=
  Dilations.dyadic_iff A h

theorem audit_square_algebra (P : Polynomial ℚ) :
    P ∈ Dilations.multipliers {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 4 ↔
      ∃ q : ℚ, P = Polynomial.C q :=
  Dilations.square_algebra P

theorem audit_decision (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ K : ℕ, ∀ m : ℕ,
          variation m (column (front A m) h m) ≤ (K:ℝ) :=
  Hausdorff.eq_order A ho

theorem audit_count (A : Set ℕ) (h K : ℕ) :
    (∀ N : ℕ, ∃ m d : ℕ, N ≤ m ∧ N ≤ d ∧ value A h m d ≤ (K:ℝ)) ↔
      ∃ E : Finset ℕ, misses A h ⊆ ↑E ∧ E.card ≤ K :=
  count_rule A h K

theorem audit_intervals (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c :=
  Trades.eq_order A ho

theorem audit_square_case :
    basisOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} = 4 ∧
    4 < restrictedOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} ∧
    ¬ Trades.SparseRule {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 4 :=
  Shadow.classical_squares

theorem audit_linear (A : Set ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c :=
  Trades.linear_eq_order A ho

theorem audit_size (A : Set ℕ) (r N : ℕ) (I : Finset (Multiset ℕ × ℕ))
    (hI : ∀ e ∈ I, Word A r e.1 ∧ Trades.Retain A r e.1 ∧
        (∀ x ∈ e.1, x ≤ N) ∧ e.2 ∈ e.1) :
    I.card ≤ r*(r*N+1) :=
  Trades.linear_size I hI

theorem audit_survivors (A : Set ℕ) (h : ℕ) :
    Set.BijOn (fun e : Multiset ℕ × ℕ => e.1.sum)
      {e | Word A h e.1 ∧ Trades.Retain A h e.1 ∧ 0 < e.2 ∧
        1 < e.1.count e.2 ∧ Trades.Above e.1 e.2}
      (ordSumset A h \ resSumset A h) :=
  Trades.defect_bijection A h


theorem audit_rank  :
    Rank.DifferenceOmega Rank.equalOrder ∧
    ∀ A : Set Rank.Tape, Rank.DifferenceOmega A → ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      ∀ x, x ∈ A ↔ (∃ h, HasOrder (toSet (f x)) h) ∧
        restrictedOrder (toSet (f x)) = basisOrder (toSet (f x)) :=
  Rank.exact_global_rank

theorem audit_finite {C : ℕ → Set Rank.Tape} (hm : Monotone C)
    (hf : ∀ i, Rank.Fsigma (C i)) {h : ℕ} (hh : 2 ≤ h) :
    ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.firstEven C (2*h-3) = f ⁻¹' Rank.boundedEqual h ∧
      ∀ x, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+1) :=
  Rank.lower_finite hm hf hh

theorem audit_dual {C : ℕ → Set Rank.Tape} (hm : Monotone C)
    (hf : ∀ i, Rank.Fsigma (C i)) {h : ℕ} (hh : 2 ≤ h) :
    ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.dualEven C (2*h-4) = f ⁻¹' Rank.equalOrder ∧
      ∀ x, HasRestrictedOrder (toSet (f x)) h :=
  Rank.lower_promise hm hf hh


theorem audit_promise (A : Set Rank.Tape) :
    (Rank.DifferenceOmega A ∧ Rank.DifferenceOmega Aᶜ) ↔
      ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∀ x, ∃ h, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x)) :=
  Rank.exact_promise_rank A


theorem audit_overlap (A : Set ℕ) (d : ℕ) (ho : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ Overlap.reaches A h (h+d+1) :=
  Overlap.characterization d A ho

theorem audit_upgrade (A : Set ℕ) (h k : ℕ) (ho : HasOrder A h) (hk : 2 ≤ k) :
    (HasRestrictedOrder A h ↔ Overlap.reaches A h k) ∧
      (Overlap.reaches A h k ↔ Overlap.perfect A h k) :=
  Overlap.gap ho hk

theorem audit_rigidity (k : ℕ) (hk : 2 ≤ k) (m : Finset ℕ) (hm : 2*k+1 ≤ m.card)
    (x t : ℕ → ℕ) (sid : Overlap.Strong x k) (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard k : Set (Finset ℕ))) :
    ∀ i ∈ m, ∃ j, x j = t i :=
  Overlap.rigid hk m hm x t sid φ size wt inj

theorem audit_extract (A : Set ℕ) (h k : ℕ) (hk : 2 ≤ k)
    (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h) :
    ∃ R P, Overlap.Flower A h R P Set.univ ∧ Overlap.Strong (Overlap.mass R P) k ∧
      ∀ i : ℕ, ¬ ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧
        ∑ a ∈ S, a = Overlap.mass R P i :=
  Overlap.bad_flower hk ho hr

theorem audit_scales_dial : ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum := by
  exact fun _ _ _ _ _ _ _ _ _ => dense_overload

theorem audit_scales_places : ∀ (A : Set ℕ) (r : ℕ) (S : Multiset ℕ),
    Aligned A → 4^r ∈ A → (∀ a ∈ S, a ∈ A) → S.Nodup → S.card ≤ 4 →
    S.sum ≡ 3*4^r [MOD 4*4^r] → 15*4^r ≤ S.sum := by
  exact fun _ _ _ => residue_floor

theorem audit_scales_negative : ∀ (A : Set ℕ) (k : ℕ), Aligned A → HasOrder A 4 → 0 < k → ¬ reaches A 4 k := by
  exact fun _ _ => basis_obstruction

theorem audit_scales_squares : ∀ k : ℕ, 0 < k → ¬ reaches {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k := by
  exact fun _ => squares_obstruction

theorem audit_scales_shifted : ∀ b : ℕ, HasOrder (shifted b) 4 ∧
    (∀ t, HasOrder (shifted b) t → 4 ≤ t) ∧
    ∀ k : ℕ, 0 < k → ¬ reaches (shifted b) 4 k := by
  exact shifted_basis

theorem audit_stencil_detector : ∀ k : ℕ, 0 < k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      ∀ (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ),
      Strong x k → (∀ e ∈ T, (φ e).card = k) →
      (∀ e ∈ T, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
      Set.InjOn φ (T : Set (Finset ℕ)) →
      ∃ e ∈ T, ∃ u ∈ φ e, x u = t 0 := by
  intro k p
  obtain ⟨T,sub,b,test⟩ := detector p
  exact ⟨T,sub,b,fun _ _ _ a s w j => test ⟨a,s,w,j⟩⟩

theorem audit_stencil_lower : ∀ (k : ℕ) (T : Finset (Finset ℕ)), 2 ≤ k → T.card ≤ k+1 →
    (∀ e ∈ T, e.card = k) → ∃ t φ, Patch T k (fun j => k * (4*k)^j) t φ ∧
      ∀ i j, k * (4*k)^j ≠ t i := by
  exact fun _ _ => short_counterexample

theorem audit_stencil_fraction : ∀ (k : ℕ) (J L : Finset ℕ) (G : Finset (Finset ℕ))
    (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ), 0 < k → 2*k+1 ≤ J.card →
    Strong x k → (∀ e ∈ G, (φ e).card = k) →
    (∀ e ∈ G, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
    Set.InjOn φ (G : Set (Finset ℕ)) → L ⊆ J →
    (∀ i ∈ L, ∀ e ∈ G, ∀ u ∈ φ e, x u ≠ t i) →
    L.card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card := by
  intro k J L G x t φ p m s a b c
  exact missing_fraction p m (show Patch G k x t φ from ⟨s,a,b,c⟩)

theorem audit_stencil_single : ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h : ℕ, HasOrder A h →
      (HasRestrictedOrder A h ↔ finite_test A h k T) ∧
      (finite_test A h k T ↔ infinite_test A h k T) := by
  exact fun _ => single_pattern

theorem audit_stencil_order : ∀ (A : Set ℕ) (h d : ℕ), HasOrder A h → (∀ t, HasOrder A t → h ≤ t) →
    let k := h + d + 1
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      (restrictedOrder A = basisOrder A ↔ infinite_test A h k T) := by
  exact fun _ _ d => single_gap d

theorem audit_stencil_budget : ∀ (A : Set ℕ) (h k : ℕ), 2 ≤ k → HasOrder A h →
    (HasRestrictedOrder A h ↔ budget_test A h k) ∧
    (budget_test A h k ↔ perfect A h k) := by
  exact fun _ _ _ => budget_equivalence

theorem audit_stencil_adaptive : ∀ (h k : ℕ) (x : ℕ → ℕ) (Y : ℕ → Multiset ℕ) (J : Finset ℕ)
    (c : ℕ → Fin h) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    0 < k → 2*k+1 ≤ J.card →
    5*k * ((J.powersetCard k) \ G).card * J.card +
    (∑ i ∈ J, offset Y c i) * (J.powersetCard k).card < J.card * (J.powersetCard k).card →
    Patch G k x (fun i => (Y i).sum) φ →
    ∃ i ∈ J, (Y i).Nodup ∧ ∃ e ∈ G, ∃ u ∈ φ e, x u = (Y i).sum := by
  exact fun _ _ _ _ _ _ _ _ => simple_coincidence

theorem audit_stencil_square : ∀ (k : ℕ) (T : Finset (Finset ℕ)), Detects k T →
    ¬ infinite_test {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k T := by
  exact fun _ _ => square_pattern

theorem audit_stencil_scale : ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k → 2*k+1 ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) = ∑ i ∈ e, (Y i).sum) →
    (J \ B).card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card := by
  exact fun _ _ _ _ _ _ _ _ _ => scale_deficit

theorem audit_fixed_answer : ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∃ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F true) := by
  exact fixed_characterization

theorem audit_fixed_cover : ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h+1)*(2*k+1) ≤ q →
      (HasRestrictedOrder A h ↔ ∃ F, covers A h k q T F false) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k q T F true) := by
  exact fun _ => cover_criterion

theorem audit_fixed_pair : (∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
      squareTriple m ∨ squareTriple n) →
    ∀ A : Set ℕ, positiveTriangles ⊆ A → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 3 k (7*(2*k+1)+1) T (Finset.range 79) true := by
  exact fun e _ i _ _ sub => triangles_cover e i sub

theorem audit_fixed_triangles : halterKochPair →
    basisOrder positiveTriangles = 3 ∧ restrictedOrder positiveTriangles = 3 ∧
      ∀ k : ℕ, fixedLaw positiveTriangles 3 k := by
  exact triangular_orders

theorem audit_fixed_shifted : ∀ b : ℕ, ∀ A : Set ℕ, shifted b ⊆ A → Aligned A →
    HasOrder A 4 ∧ (∀ t, HasOrder A t → 4 ≤ t) ∧ ∀ k : ℕ, 0 < k → ¬ fixedLaw A 4 k := by
  exact fun _ _ => shifted_fails

theorem audit_fixed_negative : ∀ k : ℕ, 0 < k → ¬ fixedLaw {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k := by
  exact fun _ => square_fails

theorem audit_complete :
    (∀ A : Set ℕ, (∃ h, HasOrder A h) →
      ((∃ t, HasRestrictedOrder A t) ↔ erdos_338.answer A)) ∧
    (∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), HasOrder A h →
      (∃ t, HasRestrictedOrder A t) → HasRestrictedOrder A (f h)) ∧
    (∀ A : Set ℕ, (∃ h, HasOrder A h) →
      (restrictedOrder A = basisOrder A ↔ erdos_338.variants.eq_order.answer A)) :=
  three_questions

#print axioms Erdos338.Rank.Diagonal.closed_live
#print axioms Erdos338.Rank.Diagonal.question_F
#print axioms Erdos338.Rank.Diagonal.simultaneous
#print axioms Erdos338.Rank.Diagonal.level_F
#print axioms Erdos338.Rank.Diagonal.first
#print axioms Erdos338.Rank.Diagonal.boolean_rank
#print axioms Erdos338.Rank.Diagonal.boolean_ambiguous
#print axioms Erdos338.Rank.Diagonal.no_boolean
#print axioms Erdos338.Rank.Diagonal.finite_and_dual
#print axioms Erdos338.Rank.Diagonal.eventual_F
#print axioms Erdos338.Rank.Diagonal.no_tail_rule
#print axioms audit_boolean_impossible
#print axioms audit_both_parities
#print axioms Erdos338.Rank.Diagonal.universal_mono
#print axioms Erdos338.Rank.Diagonal.universal_F
#print axioms Erdos338.Rank.Diagonal.match_chain
#print axioms Erdos338.Rank.Diagonal.limit_positive
#print axioms Erdos338.Rank.Diagonal.limit_nondual
#print axioms Erdos338.Rank.Diagonal.omega_preimage
#print axioms Erdos338.Rank.Diagonal.sharp_global
#print axioms Erdos338.Rank.Diagonal.finite_formula
#print axioms Erdos338.Rank.Diagonal.front_positive
#print axioms Erdos338.Rank.Diagonal.front_nondual
#print axioms Erdos338.Rank.Diagonal.finite_preimage
#print axioms Erdos338.Rank.Diagonal.front_lag
#print axioms Erdos338.Rank.Diagonal.front_cap
#print axioms Erdos338.Rank.Diagonal.successor
#print axioms Erdos338.Rank.Diagonal.level_nondual
#print axioms Erdos338.Rank.Diagonal.strict_successor
#print axioms Erdos338.Rank.Diagonal.finite_ambiguous
#print axioms Erdos338.Rank.Diagonal.strict_limit
#print axioms Erdos338.Rank.Diagonal.odd_length
#print axioms Erdos338.Rank.Diagonal.even_length
#print axioms Erdos338.Rank.Diagonal.bounded_strict
#print axioms Erdos338.Rank.Diagonal.ordinary_promise_strict
#print axioms Erdos338.Rank.Diagonal.restricted_promise_strict
#print axioms Erdos338.Four.Sharp.triple
#print axioms Erdos338.Four.Sharp.exact_orders
#print axioms Erdos338.Four.Sharp.explicit_counterexample
#print axioms CrossRead338.isRepeatedSum_one_two
#print axioms CrossRead338.isDistinctSum_zero
#print axioms CrossRead338.same_HasOrder
#print axioms CrossRead338.same_HasRestrictedOrder
#print axioms CrossRead338.same_basisOrder
#print axioms CrossRead338.same_restrictedOrder
#print axioms CrossRead338.same_answer
#print axioms CrossRead338.erdos_338.variants.eq_order
#print axioms audit_strict_successor
#print axioms audit_limit_polarity
#print axioms audit_sharp_budget
#print axioms audit_explicit_interval_basis
#print axioms audit_fc_graph
#print axioms Erdos338.Four.recover
#print axioms Erdos338.Four.forward
#print axioms Erdos338.Four.backward
#print axioms Erdos338.Four.at_budget
#print axioms Erdos338.Four.eq_order
#print axioms Erdos338.Four.Sharp.good
#print axioms Erdos338.Four.Sharp.bad
#print axioms Erdos338.Four.Sharp.six
#print axioms Erdos338.Four.Sharp.sharp
#print axioms Erdos338.Clique.automatic_injection
#print axioms Erdos338.Clique.equivalence
#print axioms Erdos338.Clique.eq_order
#print axioms audit_four_answer
#print axioms audit_no_three
#print axioms audit_clique_criterion
#print axioms Erdos338.Four.tower_gap
#print axioms Erdos338.Four.tower_repeated
#print axioms Erdos338.Four.tower_missing
#print axioms Erdos338.Four.no_four
#print axioms Erdos338.Four.squares_fail
#print axioms Erdos338.Four.triangles_84
#print axioms Erdos338.Four.triangles_pass_test
#print axioms Erdos338.Four.squares_verdict
#print axioms Erdos338.Four.triangles_verdict
#print axioms Erdos338.erdos_338
#print axioms Erdos338.erdos_338.variants.bounded_by_order
#print axioms Erdos338.erdos_338.variants.basis_after_finite_removal
#print axioms Erdos338.erdos_338.variants.same_order_after_finite_removal
#print axioms Erdos338.hhp_2007_conjecture_1
#print axioms Erdos338.lower_bound_f3
#print axioms Erdos338.lower_bound_f4
#print axioms Erdos338.locallyComplete_isGδ
#print axioms Erdos338.eq_order_continuous_fin_reduction
#print axioms Erdos338.eq_order_not_isGδ
#print axioms Erdos338.eq_order_two_iff_double_or_three_ap
#print axioms Erdos338.core_le
#print axioms Erdos338.core_closed
#print axioms Erdos338.core_bound
#print axioms Erdos338.energy_cons
#print axioms Erdos338.energy_bound
#print axioms Erdos338.repair
#print axioms Erdos338.locked_le
#print axioms Erdos338.locked_stable
#print axioms Erdos338.core_le_locked
#print axioms Erdos338.low_stable
#print axioms Erdos338.locked_low
#print axioms Erdos338.mem_box
#print axioms Erdos338.pad_word
#print axioms Erdos338.pad_sum
#print axioms Erdos338.pad_unmarked
#print axioms Erdos338.expansion_of_restricted
#print axioms Erdos338.finite_failures
#print axioms Erdos338.restricted_of_expansion
#print axioms Erdos338.locked_iff
#print axioms Erdos338.order_of_restricted
#print axioms Erdos338.basisOrder_le
#print axioms Erdos338.restrictedOrder_le
#print axioms Erdos338.ordinary_le_restricted
#print axioms Erdos338.attained_restricted
#print axioms Erdos338.relation_test
#print axioms Erdos338.eq_order_low
#print axioms Erdos338.Hausdorff.atom_coe
#print axioms Erdos338.Hausdorff.pos
#print axioms Erdos338.Hausdorff.mono
#print axioms Erdos338.Hausdorff.half
#print axioms Erdos338.Hausdorff.gap_pos
#print axioms Erdos338.Hausdorff.separated
#print axioms Erdos338.Hausdorff.nonneg
#print axioms Erdos338.Hausdorff.total
#print axioms Erdos338.Hausdorff.cell_pos
#print axioms Erdos338.Hausdorff.scale_nonneg
#print axioms Erdos338.Hausdorff.leakage
#print axioms Erdos338.Hausdorff.kept
#print axioms Erdos338.Hausdorff.intrusion
#print axioms Erdos338.Hausdorff.fold_atom
#print axioms Erdos338.Hausdorff.expansion
#print axioms Erdos338.Hausdorff.table
#print axioms Erdos338.Hausdorff.total_first
#print axioms Erdos338.Hausdorff.trial_bound
#print axioms Erdos338.Hausdorff.entry_atom
#print axioms Erdos338.Hausdorff.entry_sum
#print axioms Erdos338.Hausdorff.entry_column
#print axioms Erdos338.Hausdorff.upper
#print axioms Erdos338.Hausdorff.lower
#print axioms Erdos338.Trades.totals_sub
#print axioms Erdos338.Trades.cancel
#print axioms Erdos338.Trades.min_trade
#print axioms Erdos338.Trades.split
#print axioms Erdos338.Trades.req
#print axioms Erdos338.Trades.pair_count
#print axioms Erdos338.Trades.pair_other
#print axioms Erdos338.Trades.accepts
#print axioms Erdos338.Trades.advance
#print axioms Erdos338.Trades.separate
#print axioms Erdos338.Trades.element_le
#print axioms Erdos338.Trades.small_total
#print axioms Erdos338.Trades.large_slot
#print axioms Erdos338.Trades.rule_of_restricted
#print axioms Erdos338.Trades.descend
#print axioms Erdos338.Trades.restricted_of_rule
#print axioms Erdos338.Trades.exact_rule
#print axioms Erdos338.Trades.two_minimal
#print axioms Erdos338.Trades.endpoint
#print axioms Erdos338.Trades.prune
#print axioms Erdos338.Trades.sparse_exact
#print axioms Erdos338.Trades.eq_order
#print axioms Erdos338.Trades.earlier_irrefl
#print axioms Erdos338.Trades.earlier_trans
#print axioms Erdos338.Trades.first_difference
#print axioms Erdos338.Trades.first_strict
#print axioms Erdos338.Trades.better_trans
#print axioms Erdos338.Trades.better_irrefl
#print axioms Erdos338.Trades.counts_bound
#print axioms Erdos338.Trades.excess_bound
#print axioms Erdos338.Trades.better_total
#print axioms Erdos338.Trades.exchange
#print axioms Erdos338.Trades.no_rise
#print axioms Erdos338.Trades.first_better
#print axioms Erdos338.Trades.second_better
#print axioms Erdos338.Trades.finite_best
#print axioms Erdos338.Trades.best_exists
#print axioms Erdos338.Trades.best_unique
#print axioms Erdos338.Trades.duplicate_le
#print axioms Erdos338.Trades.duplicate_lt
#print axioms Erdos338.Trades.duplicate
#print axioms Erdos338.Trades.delete_duplicate
#print axioms Erdos338.Trades.conformal
#print axioms Erdos338.Trades.flip_identity
#print axioms Erdos338.Trades.veto_of_equiv
#print axioms Erdos338.Trades.retain_best
#print axioms Erdos338.Trades.highest
#print axioms Erdos338.Trades.subretained
#print axioms Erdos338.Trades.no_cover
#print axioms Erdos338.Trades.forced_of_fail
#print axioms Erdos338.Trades.linear_exact
#print axioms Erdos338.Trades.linear_eq_order
#print axioms Erdos338.Dilations.product
#print axioms Erdos338.Dilations.mono_scale
#print axioms Erdos338.Dilations.mem_fiber
#print axioms Erdos338.Dilations.row_mem
#print axioms Erdos338.Dilations.coeff_mem
#print axioms Erdos338.Dilations.ordered
#print axioms Erdos338.Dilations.recover
#print axioms Erdos338.Dilations.row_entry
#print axioms Erdos338.Dilations.level_perm
#print axioms Erdos338.Dilations.cost_diag
#print axioms Erdos338.Dilations.cost_off
#print axioms Erdos338.Dilations.odd_det
#print axioms Erdos338.Dilations.unit_det
#print axioms Erdos338.Dilations.norm_entry
#print axioms Erdos338.Dilations.full
#print axioms Erdos338.Dilations.point_test
#print axioms Erdos338.Dilations.fixed
#print axioms Erdos338.Dilations.sign_zero
#print axioms Erdos338.Dilations.kill
#print axioms Erdos338.Dilations.necessary
#print axioms Erdos338.Dilations.shift_zero
#print axioms Erdos338.Dilations.shift_add
#print axioms Erdos338.Dilations.shift_mul
#print axioms Erdos338.Dilations.move_mono
#print axioms Erdos338.Dilations.move_all
#print axioms Erdos338.Dilations.moves
#print axioms Erdos338.Dilations.shift_realized
#print axioms Erdos338.Dilations.consecutive
#print axioms Erdos338.Dilations.large_shifts
#print axioms Erdos338.Dilations.large_member
#print axioms Erdos338.Dilations.contains
#print axioms Erdos338.Dilations.stable
#print axioms Erdos338.Dilations.cutoff
#print axioms Erdos338.Dilations.sufficient
#print axioms Erdos338.Dilations.test_iff
#print axioms Erdos338.Dilations.eq_order
#print axioms Erdos338.Dilations.support_shift
#print axioms Erdos338.Dilations.monomial_iff
#print axioms Erdos338.Dilations.supported
#print axioms Erdos338.Dilations.derivative_support
#print axioms Erdos338.Dilations.powers
#print axioms Erdos338.Dilations.differential_iff
#print axioms Erdos338.Dilations.differential_eq
#print axioms Erdos338.Overlap.replaceAt_mem
#print axioms Erdos338.Overlap.replaceAt_sum
#print axioms Erdos338.Overlap.FullMatch.propagate
#print axioms Erdos338.Overlap.FullMatch.distinguishes
#print axioms Erdos338.Overlap.FullMatch.loss
#print axioms Erdos338.Overlap.FullMatch.crosses
#print axioms Erdos338.Overlap.FullMatch.common
#print axioms Erdos338.Overlap.alternatives
#print axioms Erdos338.Overlap.FullMatch.diagonal
#print axioms Erdos338.Overlap.FullMatch.star
#print axioms Erdos338.Overlap.FullMatch.weights
#print axioms Erdos338.Overlap.FullMatch.realize
#print axioms Erdos338.Overlap.rigid
#print axioms Erdos338.Overlap.positive_part
#print axioms Erdos338.Overlap.empty_root
#print axioms Erdos338.Overlap.maximal_root
#print axioms Erdos338.Overlap.avoid_initial
#print axioms Erdos338.Overlap.far_petals
#print axioms Erdos338.Overlap.symbol_le_total
#print axioms Erdos338.Overlap.total_le_size
#print axioms Erdos338.Overlap.has_largest
#print axioms Erdos338.Overlap.gap_compare
#print axioms Erdos338.Overlap.equal_indices
#print axioms Erdos338.Overlap.strong_of_gap
#print axioms Erdos338.Overlap.bad_flower_gap
#print axioms Erdos338.Overlap.bad_flower
#print axioms Erdos338.Overlap.half_blocks
#print axioms Erdos338.Overlap.spoiled_bound
#print axioms Erdos338.Overlap.few_spoiled
#print axioms Erdos338.Overlap.complete_block
#print axioms Erdos338.Overlap.dense_realize
#print axioms Erdos338.Overlap.assignments
#print axioms Erdos338.Overlap.common_assignment
#print axioms Erdos338.Overlap.private_label
#print axioms Erdos338.Overlap.no_repair
#print axioms Erdos338.Overlap.slots
#print axioms Erdos338.Overlap.joint_slots
#print axioms Erdos338.Overlap.perfect_reaches
#print axioms Erdos338.Overlap.low_cost
#print axioms Erdos338.Overlap.clean_word
#print axioms Erdos338.Overlap.one_row
#print axioms Erdos338.Overlap.Flower.mono
#print axioms Erdos338.Overlap.from_overlap
#print axioms Erdos338.Overlap.petal_injective
#print axioms Erdos338.Overlap.rare
#print axioms Erdos338.Overlap.extra_support
#print axioms Erdos338.Overlap.fill
#print axioms Erdos338.Overlap.full_overlap
#print axioms Erdos338.Overlap.positive_order
#print axioms Erdos338.Overlap.gap
#print axioms Erdos338.Overlap.at_least_order
#print axioms Erdos338.Overlap.characterization
#print axioms Erdos338.seed
#print axioms Erdos338.row_word
#print axioms Erdos338.rows_of_hit
#print axioms Erdos338.finite_law
#print axioms Erdos338.eventually_iff_full
#print axioms Erdos338.equality_by_residues
#print axioms Erdos338.commonMod_dvd
#print axioms Erdos338.commonMod_pos
#print axioms Erdos338.fibre
#print axioms Erdos338.sample_exists
#print axioms Erdos338.replace_class
#print axioms Erdos338.sample_law
#print axioms Erdos338.initial_iff
#print axioms Erdos338.low_colour
#print axioms Erdos338.low_card
#print axioms Erdos338.low_sparse
#print axioms Erdos338.lower_after_removal
#print axioms Erdos338.Lower.mono
#print axioms Erdos338.period_bound
#print axioms Erdos338.periods_of_density
#print axioms Erdos338.supercritical_law
#print axioms Erdos338.supercritical_equality
#print axioms Erdos338.full_iff
#print axioms Erdos338.finite_test
#print axioms Erdos338.finite_equality_test
#print axioms Erdos338.walk_zero
#print axioms Erdos338.walk_succ
#print axioms Erdos338.gap_end
#print axioms Erdos338.step_gap
#print axioms Erdos338.gap_order
#print axioms Erdos338.even_pairs
#print axioms Erdos338.lower_of_count
#print axioms Erdos338.even_off_diagonal
#print axioms Erdos338.ordinary_two
#print axioms Erdos338.two_restricted
#print axioms Erdos338.two_equality
#print axioms Erdos338.walk_parity
#print axioms Erdos338.gap_odd
#print axioms Erdos338.drop_pair
#print axioms Erdos338.late_window
#print axioms Erdos338.many_even_pairs
#print axioms Erdos338.lowbound_mono
#print axioms Erdos338.rows_in_mix
#print axioms Erdos338.enrich_hit
#print axioms Erdos338.enrich_alternative
#print axioms Erdos338.Hits.mono
#print axioms Erdos338.finite_enrichment
#print axioms Erdos338.enrich_self
#print axioms Erdos338.restricted_dichotomy
#print axioms Erdos338.restricted_enrichment
#print axioms Erdos338.Probes.leaf_bound
#print axioms Erdos338.Probes.obstruction_bound
#print axioms Erdos338.Probes.signed_witness
#print axioms Erdos338.Probes.compress_types
#print axioms Erdos338.Shadow.square
#print axioms Erdos338.Shadow.residues
#print axioms Erdos338.Shadow.reduce
#print axioms Erdos338.Shadow.rigid
#print axioms Erdos338.Shadow.three
#print axioms Erdos338.Shadow.in_alphabet
#print axioms Erdos338.Shadow.forced_value
#print axioms Erdos338.Shadow.sum_count
#print axioms Erdos338.Shadow.forced_count
#print axioms Erdos338.Shadow.no_trade
#print axioms Erdos338.Shadow.scale_bound
#print axioms Erdos338.Shadow.forced_scales
#print axioms Erdos338.Shadow.rules_fail
#print axioms Erdos338.Shadow.not_four
#print axioms Erdos338.Shadow.high_order
#print axioms Erdos338.Shadow.lower
#print axioms Erdos338.Shadow.strip
#print axioms Erdos338.Shadow.upper
#print axioms Erdos338.Shadow.between
#print axioms Erdos338.Shadow.classical_squares
#print axioms Erdos338.Quadratic.forbid_factor
#print axioms Erdos338.Quadratic.reverse_exponent
#print axioms Erdos338.Quadratic.reverse_factor
#print axioms Erdos338.Quadratic.binary_escape
#print axioms Erdos338.Quadratic.norm_factor
#print axioms Erdos338.Quadratic.prime_obstruction
#print axioms Erdos338.Quadratic.haensch_kane_one
#print axioms Erdos338.Quadratic.haensch_kane_seven
#print axioms Erdos338.Trades.ceiling
#print axioms Erdos338.Trades.retained_bound
#print axioms Erdos338.Trades.linear_size
#print axioms Erdos338.Trades.survivor_unique
#print axioms Erdos338.Trades.survivor_defect
#print axioms Erdos338.Trades.defect_survivor
#print axioms Erdos338.Trades.defect_bijection
#print axioms Erdos338.Dilations.shift_hit
#print axioms Erdos338.Dilations.eventually_mod
#print axioms Erdos338.Dilations.lead_shift
#print axioms Erdos338.Dilations.local_test
#print axioms Erdos338.Dilations.local_equality
#print axioms Erdos338.Dilations.lift_list
#print axioms Erdos338.Dilations.full_local
#print axioms Erdos338.Dilations.nonconstant
#print axioms Erdos338.Dilations.squareSupply
#print axioms Erdos338.Dilations.sq_constants
#print axioms Erdos338.Dilations.square_algebra
#print axioms Erdos338.Dilations.mem_degrees
#print axioms Erdos338.Dilations.realize_prefix
#print axioms Erdos338.Dilations.finite_shift
#print axioms Erdos338.Dilations.transfer
#print axioms Erdos338.Dilations.reflected
#print axioms Erdos338.Dilations.size_miss
#print axioms Erdos338.Dilations.size_hit
#print axioms Erdos338.Dilations.dyadic_iff
#print axioms Erdos338.Dilations.dyadic_eq
#print axioms Erdos338.Rank.agree_initial
#print axioms Erdos338.Rank.cylinder_open
#print axioms Erdos338.Rank.continuous_of_agree
#print axioms Erdos338.Rank.out_prefix
#print axioms Erdos338.Rank.has_cost
#print axioms Erdos338.Rank.cost_spec
#print axioms Erdos338.Rank.cost_le
#print axioms Erdos338.Rank.cost_mono
#print axioms Erdos338.Rank.cost_local
#print axioms Erdos338.Rank.uniform_tail
#print axioms Erdos338.Rank.finite_uniform
#print axioms Erdos338.Rank.cost_grows
#print axioms Erdos338.Rank.height_le
#print axioms Erdos338.Rank.height_bound
#print axioms Erdos338.Rank.height_local
#print axioms Erdos338.Rank.height_continuous
#print axioms Erdos338.Rank.constant_tail
#print axioms Erdos338.Rank.eventual_height
#print axioms Erdos338.Rank.height_test
#print axioms Erdos338.Rank.large_left
#print axioms Erdos338.Rank.left_step
#print axioms Erdos338.Rank.left_strict
#print axioms Erdos338.Rank.scale_index
#print axioms Erdos338.Rank.gap_end
#print axioms Erdos338.Rank.scale_target
#print axioms Erdos338.Rank.gap_small
#print axioms Erdos338.Rank.ordinary_limit
#print axioms Erdos338.Rank.distinct_limit
#print axioms Erdos338.Rank.tri_positive
#print axioms Erdos338.Rank.member
#print axioms Erdos338.Rank.bits_continuous
#print axioms Erdos338.Rank.solid
#print axioms Erdos338.Rank.local_ordinary
#print axioms Erdos338.Rank.local_restricted
#print axioms Erdos338.Rank.large_hole
#print axioms Erdos338.Rank.total_multiset
#print axioms Erdos338.Rank.forced_ord
#print axioms Erdos338.Rank.forced_sep
#print axioms Erdos338.Rank.order_iff
#print axioms Erdos338.Rank.restricted_iff
#print axioms Erdos338.Rank.positive_order
#print axioms Erdos338.Rank.equal_iff
#print axioms Erdos338.Rank.closed_local
#print axioms Erdos338.Rank.closed_O
#print axioms Erdos338.Rank.closed_R
#print axioms Erdos338.Rank.tailClosed
#print axioms Erdos338.Rank.chain_mono
#print axioms Erdos338.Rank.chain_F
#print axioms Erdos338.Rank.upper_identity
#print axioms Erdos338.Rank.upper_global
#print axioms Erdos338.Rank.legal_height
#print axioms Erdos338.Rank.continuous_tapeOf
#print axioms Erdos338.Rank.exact_even
#print axioms Erdos338.Rank.exact_odd
#print axioms Erdos338.Rank.forced_three
#print axioms Erdos338.Rank.lower_identity
#print axioms Erdos338.Rank.pieces_match
#print axioms Erdos338.Rank.encode_chain
#print axioms Erdos338.Rank.exact_global_rank
#print axioms Erdos338.Rank.one_distinct
#print axioms Erdos338.Rank.bounded_iff
#print axioms Erdos338.Rank.short_even
#print axioms Erdos338.Rank.short_odd
#print axioms Erdos338.Rank.first_at_zero
#print axioms Erdos338.Rank.first_short
#print axioms Erdos338.Rank.upper_finite
#print axioms Erdos338.Rank.legal_even
#print axioms Erdos338.Rank.all_budgets
#print axioms Erdos338.Rank.simulate_bounded
#print axioms Erdos338.Rank.cap_mono
#print axioms Erdos338.Rank.cap_F
#print axioms Erdos338.Rank.first_cap
#print axioms Erdos338.Rank.lower_finite
#print axioms Erdos338.Rank.alternative_entry
#print axioms Erdos338.Rank.dual_cap
#print axioms Erdos338.Rank.upper_promise
#print axioms Erdos338.Rank.lower_promise
#print axioms Erdos338.Rank.start_exists
#print axioms Erdos338.Rank.start_parity
#print axioms Erdos338.Rank.union_F
#print axioms Erdos338.Rank.lag_mono
#print axioms Erdos338.Rank.lag_F
#print axioms Erdos338.Rank.lag_flip
#print axioms Erdos338.Rank.interlace_mono
#print axioms Erdos338.Rank.interlace_F
#print axioms Erdos338.Rank.start_interlace
#print axioms Erdos338.Rank.interlace_entry
#print axioms Erdos338.Rank.covered_chain
#print axioms Erdos338.Rank.F_preimage
#print axioms Erdos338.Rank.exact_promise_upper
#print axioms Erdos338.Rank.exact_promise_lower
#print axioms Erdos338.Rank.exact_promise_rank
#print axioms Erdos338.Overlap.Scales.square_division
#print axioms Erdos338.Overlap.Scales.square_residue
#print axioms Erdos338.Overlap.Scales.square_aligned
#print axioms Erdos338.Overlap.Scales.split_layer
#print axioms Erdos338.Overlap.Scales.uniform_sum
#print axioms Erdos338.Overlap.Scales.four_carry
#print axioms Erdos338.Overlap.Scales.divide_layer
#print axioms Erdos338.Overlap.Scales.separated_cost
#print axioms Erdos338.Overlap.Scales.three_units
#print axioms Erdos338.Overlap.Scales.layer_cost
#print axioms Erdos338.Overlap.Scales.residue_floor
#print axioms Erdos338.Overlap.Scales.four_symbols
#print axioms Erdos338.Overlap.Scales.adjacent_powers
#print axioms Erdos338.Overlap.Scales.all_late_pairs
#print axioms Erdos338.Overlap.Scales.ladder
#print axioms Erdos338.Overlap.Scales.equal_digits
#print axioms Erdos338.Overlap.Scales.weight_by_count
#print axioms Erdos338.Overlap.Scales.pair_weight
#print axioms Erdos338.Overlap.Scales.digit_identity
#print axioms Erdos338.Overlap.Scales.ResidueBlock.corner
#print axioms Erdos338.Overlap.Scales.ResidueBlock.distinct
#print axioms Erdos338.Overlap.Scales.ResidueBlock.old_labels
#print axioms Erdos338.Overlap.Scales.ResidueBlock.labelling
#print axioms Erdos338.Overlap.Scales.move_bad
#print axioms Erdos338.Overlap.Scales.majority_block
#print axioms Erdos338.Overlap.Scales.zero_shift
#print axioms Erdos338.Overlap.Scales.displacement
#print axioms Erdos338.Overlap.Scales.group_overload
#print axioms Erdos338.Overlap.Scales.geometric
#print axioms Erdos338.Overlap.Scales.below_dial
#print axioms Erdos338.Overlap.Scales.ResidueBlock.low_group
#print axioms Erdos338.Overlap.Scales.block_overload
#print axioms Erdos338.Overlap.Scales.dense_overload
#print axioms Erdos338.Overlap.Scales.packing_bound
#print axioms Erdos338.Overlap.Scales.triple_weight
#print axioms Erdos338.Overlap.Scales.triple_flower
#print axioms Erdos338.Overlap.Scales.triple_active
#print axioms Erdos338.Overlap.Scales.excludes_match
#print axioms Erdos338.Overlap.Scales.excludes_reaches
#print axioms Erdos338.Overlap.Scales.basis_obstruction
#print axioms Erdos338.Overlap.Scales.squares_obstruction
#print axioms Erdos338.Overlap.Scales.least_four
#print axioms Erdos338.Overlap.Scales.square_low
#print axioms Erdos338.Overlap.Scales.shifted_aligned
#print axioms Erdos338.Overlap.Scales.odd_slots
#print axioms Erdos338.Overlap.Scales.even_shift
#print axioms Erdos338.Overlap.Scales.four_raised
#print axioms Erdos338.Overlap.Scales.shifted_order
#print axioms Erdos338.Overlap.Scales.shifted_interval
#print axioms Erdos338.Overlap.Scales.shifted_basis
#print axioms Erdos338.Overlap.Stencil.Patch.restrict
#print axioms Erdos338.Overlap.Stencil.Patch.loss
#print axioms Erdos338.Overlap.Stencil.Patch.transport
#print axioms Erdos338.Overlap.Stencil.corner
#print axioms Erdos338.Overlap.Stencil.slide_step
#print axioms Erdos338.Overlap.Stencil.Separate.step
#print axioms Erdos338.Overlap.Stencil.path_card
#print axioms Erdos338.Overlap.Stencil.diagonal_path
#print axioms Erdos338.Overlap.Stencil.Patch.common
#print axioms Erdos338.Overlap.Stencil.Patch.survive
#print axioms Erdos338.Overlap.Stencil.Patch.center
#print axioms Erdos338.Overlap.Stencil.star_member
#print axioms Erdos338.Overlap.Stencil.star_subset
#print axioms Erdos338.Overlap.Stencil.star_card
#print axioms Erdos338.Overlap.Stencil.template
#print axioms Erdos338.Overlap.Stencil.uniform
#print axioms Erdos338.Overlap.Stencil.shift_mem
#print axioms Erdos338.Overlap.Stencil.shift_layer
#print axioms Erdos338.Overlap.Stencil.transitive
#print axioms Erdos338.Overlap.Stencil.uniform_point
#print axioms Erdos338.Overlap.Stencil.uniform_group
#print axioms Erdos338.Overlap.Stencil.Patch.pull
#print axioms Erdos338.Overlap.Stencil.coverage
#print axioms Erdos338.Overlap.Stencil.missing_fraction
#print axioms Erdos338.Overlap.Stencil.realize
#print axioms Erdos338.Overlap.Stencil.separator
#print axioms Erdos338.Overlap.Stencil.tag_index
#print axioms Erdos338.Overlap.Stencil.tag_inj
#print axioms Erdos338.Overlap.Stencil.tag_large
#print axioms Erdos338.Overlap.Stencil.tag_disjoint
#print axioms Erdos338.Overlap.Stencil.code_size
#print axioms Erdos338.Overlap.Stencil.code_inj
#print axioms Erdos338.Overlap.Stencil.digit_gap
#print axioms Erdos338.Overlap.Stencil.label_strong
#print axioms Erdos338.Overlap.Stencil.row_distinct
#print axioms Erdos338.Overlap.Stencil.tag_sum
#print axioms Erdos338.Overlap.Stencil.code_sum
#print axioms Erdos338.Overlap.Stencil.short_counterexample
#print axioms Erdos338.Overlap.Stencil.no_short_test
#print axioms Erdos338.Overlap.Stencil.finite_to_infinite
#print axioms Erdos338.Overlap.Stencil.slots
#print axioms Erdos338.Overlap.Stencil.present
#print axioms Erdos338.Overlap.Stencil.perfect_test
#print axioms Erdos338.Overlap.Stencil.detector
#print axioms Erdos338.Overlap.Stencil.Detects.restricted
#print axioms Erdos338.Overlap.Stencil.Detects.equivalences
#print axioms Erdos338.Overlap.Stencil.single_pattern
#print axioms Erdos338.Overlap.Stencil.single_gap
#print axioms Erdos338.Overlap.Stencil.fits
#print axioms Erdos338.Overlap.Stencil.simple_coincidence
#print axioms Erdos338.Overlap.Stencil.budget_reverse
#print axioms Erdos338.Overlap.Stencil.budget_equivalence
#print axioms Erdos338.Overlap.Stencil.scale_strong
#print axioms Erdos338.Overlap.Stencil.clean_gap
#print axioms Erdos338.Overlap.Stencil.scale_deficit
#print axioms Erdos338.Overlap.Stencil.scale_pattern
#print axioms Erdos338.Overlap.Stencil.aligned_pattern
#print axioms Erdos338.Overlap.Stencil.square_pattern
#print axioms Erdos338.Overlap.few_receivers
#print axioms Erdos338.Overlap.few_senders
#print axioms Erdos338.Overlap.choose_private
#print axioms Erdos338.Overlap.short_display
#print axioms Erdos338.Overlap.Flower.tail
#print axioms Erdos338.Overlap.Flower.sample
#print axioms Erdos338.Overlap.spaced_injective
#print axioms Erdos338.Overlap.cover_forward
#print axioms Erdos338.Overlap.covers.spaced_version
#print axioms Erdos338.Overlap.cover_reverse
#print axioms Erdos338.Overlap.cover_criterion
#print axioms Erdos338.Overlap.fixed_forward
#print axioms Erdos338.Overlap.fixed_iff
#print axioms Erdos338.Overlap.fixed_characterization
#print axioms Erdos338.Overlap.triangles_iff
#print axioms Erdos338.Overlap.triple_lift
#print axioms Erdos338.Overlap.omit_zero
#print axioms Erdos338.Overlap.two_lifts
#print axioms Erdos338.Overlap.one_exception
#print axioms Erdos338.Overlap.triangles_cover
#print axioms Erdos338.Overlap.triangles_pass
#print axioms Erdos338.Overlap.fixed_patterns
#print axioms Erdos338.Overlap.square_fails
#print axioms Erdos338.Overlap.aligned_fails
#print axioms Erdos338.Overlap.shifted_fails
#print axioms Erdos338.Overlap.tri_residue
#print axioms Erdos338.Overlap.tri_minimal
#print axioms Erdos338.Overlap.triangular_order
#print axioms Erdos338.Overlap.triangular_orders
#print axioms Erdos338.Hausdorff.mem_prefix
#print axioms Erdos338.Hausdorff.upper_prefix
#print axioms Erdos338.Hausdorff.finite_test
#print axioms Erdos338.Hausdorff.count_rule
#print axioms Erdos338.Hausdorff.uniform
#print axioms Erdos338.Hausdorff.eq_order
#print axioms Erdos338.erdos_338.variants.eq_order
#print axioms Erdos338.three_questions
#print axioms Erdos338.Hausdorff.uniform_local
#print axioms Erdos338.Hausdorff.at_exact_order
#print axioms Erdos338.Hausdorff.not_Gdelta
#print axioms Erdos338.Hausdorff.finite_open
#print axioms Erdos338.Hausdorff.closed_stage
#print axioms Erdos338.Hausdorff.closed_bound
#print axioms Erdos338.Hausdorff.sharp_Borel
#print axioms Erdos338.Hausdorff.witness_bound
#print axioms Erdos338.Hausdorff.finite_limit
#print axioms Erdos338.Hausdorff.infinite_limit
#print axioms audit_scales_dial
#print axioms audit_scales_places
#print axioms audit_scales_negative
#print axioms audit_scales_squares
#print axioms audit_scales_shifted
#print axioms audit_stencil_detector
#print axioms audit_stencil_lower
#print axioms audit_stencil_fraction
#print axioms audit_stencil_single
#print axioms audit_stencil_order
#print axioms audit_stencil_budget
#print axioms audit_stencil_adaptive
#print axioms audit_stencil_square
#print axioms audit_stencil_scale
#print axioms audit_fixed_answer
#print axioms audit_fixed_cover
#print axioms audit_fixed_pair
#print axioms audit_fixed_triangles
#print axioms audit_fixed_shifted
#print axioms audit_fixed_negative
#print axioms audit_overlap
#print axioms audit_upgrade
#print axioms audit_rigidity
#print axioms audit_extract
#print axioms audit_promise
#print axioms audit_rank
#print axioms audit_finite
#print axioms audit_dual
#print axioms audit_differential
#print axioms audit_binomial
#print axioms audit_grid
#print axioms audit_square_algebra
#print axioms audit_decision
#print axioms audit_count
#print axioms audit_complete
#print axioms audit_intervals
#print axioms audit_square_case
#print axioms audit_linear
#print axioms audit_size
#print axioms audit_survivors

-- Separating the comparison type from the proof checks that the changed type elaborates.
set_option maxHeartbeats 2400000 in
example (A : Set ℕ) (_ho : ∃ h, HasOrder A h) (h K m : ℕ) : True := by
  let _target : Prop := basisOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ K : ℕ, ∀ m : ℕ,
          variation m (column (front A m) h m) ≤ (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := restrictedOrder A = basisOrder A →
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ K : ℕ, ∀ m : ℕ,
          variation m (column (front A m) h m) ≤ (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∀ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ K : ℕ, ∀ m : ℕ,
          variation m (column (front A m) h m) ≤ (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h < t) ∧
        ∃ K : ℕ, ∀ m : ℕ,
          variation m (column (front A m) h m) ≤ (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∀ K : ℕ, ∀ m : ℕ,
          variation m (column (front A m) h m) ≤ (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ K : ℕ, ∃ m : ℕ,
          variation m (column (front A m) h m) ≤ (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ K : ℕ, ∀ m : ℕ,
          variation (m+1) (column (front A m) h m) ≤ (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ K : ℕ, ∀ m : ℕ,
          variation m (column (front A m) (h+1) m) ≤ (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ K : ℕ, ∀ m : ℕ,
          variation m (column (front A m) h m) ≥ (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ K : ℕ, ∀ m : ℕ,
          variation m (column (front A m) h m) < (K:ℝ)
  fail_if_success
    have _changed : _target := audit_decision A _ho
  let _target : Prop := (∃ N : ℕ, ∃ m d : ℕ, N ≤ m ∧ N ≤ d ∧ value A h m d ≤ (K:ℝ)) ↔
      ∃ E : Finset ℕ, misses A h ⊆ ↑E ∧ E.card ≤ K
  fail_if_success
    have _changed : _target := audit_count A h K
  let _target : Prop := (∀ N : ℕ, ∀ m d : ℕ, N ≤ m ∧ N ≤ d ∧ value A h m d ≤ (K:ℝ)) ↔
      ∃ E : Finset ℕ, misses A h ⊆ ↑E ∧ E.card ≤ K
  fail_if_success
    have _changed : _target := audit_count A h K
  let _target : Prop := (∀ N : ℕ, ∃ m d : ℕ, N ≤ m ∧ N = d ∧ value A h m d ≤ (K:ℝ)) ↔
      ∃ E : Finset ℕ, misses A h ⊆ ↑E ∧ E.card ≤ K
  fail_if_success
    have _changed : _target := audit_count A h K
  let _target : Prop := (∀ N : ℕ, ∃ m d : ℕ, N ≤ m ∧ N ≤ d ∧ value A h m (d+1) ≤ (K:ℝ)) ↔
      ∃ E : Finset ℕ, misses A h ⊆ ↑E ∧ E.card ≤ K
  fail_if_success
    have _changed : _target := audit_count A h K
  let _target : Prop := (∀ N : ℕ, ∃ m d : ℕ, N ≤ m ∧ N ≤ d ∧ value A h m d ≤ (K:ℝ)) ↔
      ∃ E : Finset ℕ, misses A (h+1) ⊆ ↑E ∧ E.card ≤ K
  fail_if_success
    have _changed : _target := audit_count A h K
  let _target : Prop := (∀ N : ℕ, ∃ m d : ℕ, N ≤ m ∧ N ≤ d ∧ value A h m d ≤ (K:ℝ)) ↔
      ∃ E : Finset ℕ, misses A h ⊆ ↑E ∧ E.card = K
  fail_if_success
    have _changed : _target := audit_count A h K
  let _target : Prop := HasOrder A h ↔ bounded A h
  fail_if_success
    have _changed : _target := Erdos338.Hausdorff.uniform A h
  let _target : Prop := HasRestrictedOrder A h ↔ bounded A (h+1)
  fail_if_success
    have _changed : _target := Erdos338.Hausdorff.uniform A h
  let _target : Prop := HasRestrictedOrder A h → bounded A h
  fail_if_success
    have _changed : _target := Erdos338.Hausdorff.uniform A h
  let _target : Prop := HasRestrictedOrder A h ↔ ¬ bounded A h
  fail_if_success
    have _changed : _target := Erdos338.Hausdorff.uniform A h
  let _target : Prop := h ∈ front A m ↔ h < m ∧ h ∈ A
  fail_if_success
    have _changed : _target := Erdos338.Hausdorff.mem_prefix (A:=A) (m:=m) (a:=h)
  trivial

example (A : Set ℕ) (_ha : HalfIntervals A) (L k : ℕ) : True := by
  let _target : Prop := ∃ J > L, ∀ c ≥ J, ∃ X : Finset ℕ, X.card = k ∧
      ∀ x ∈ X, L ≤ x ∧ x < J ∧ x ∈ A ∧ (2*c-x) ∈ A ∧ x < 2*c-x
  fail_if_success
    have _changed : _target := many_even_pairs _ha L k
  let _target : Prop := ∃ J ≥ L, ∀ c ≥ L, ∃ X : Finset ℕ, X.card = k ∧
      ∀ x ∈ X, L ≤ x ∧ x < J ∧ x ∈ A ∧ (2*c-x) ∈ A ∧ x < 2*c-x
  fail_if_success
    have _changed : _target := many_even_pairs _ha L k
  let _target : Prop := ∃ J ≥ L, ∀ c ≥ J, ∃ X : Finset ℕ, X.card = k+1 ∧
      ∀ x ∈ X, L ≤ x ∧ x < J ∧ x ∈ A ∧ (2*c-x) ∈ A ∧ x < 2*c-x
  fail_if_success
    have _changed : _target := many_even_pairs _ha L k
  let _target : Prop := ∃ J ≥ L, ∀ c ≥ J, ∃ X : Finset ℕ, X.card = k ∧
      ∀ x ∈ X, L ≤ x ∧ x ≤ J ∧ x ∈ A ∧ (2*c-x) ∈ A ∧ x < 2*c-x
  fail_if_success
    have _changed : _target := many_even_pairs _ha L k
  let _target : Prop := ∃ J ≥ L, ∀ c ≥ J, ∃ X : Finset ℕ, X.card = k ∧
      ∀ x ∈ X, L ≤ x ∧ x < J ∧ x ∈ A ∧ (2*c+1-x) ∈ A ∧ x < 2*c+1-x
  fail_if_success
    have _changed : _target := many_even_pairs _ha L k
  trivial

example (A : Set ℕ) (_κ : MultiKneser) (h : ℕ) (d ε : ℝ) (_hh : 2 ≤ h) (_hd : 0 < d) (_he : 0 < ε) : True := by
  let _target : Prop := let M := commonMod (cutoffLoss h ε)
    ∃ W : Finset ℕ, W.card < M*h ∧ (↑W : Set ℕ) ⊆ A ∧
      ∀ B : Set ℕ, B ⊆ A → Lower B d →
        Lower {n | Hits (B ∪ ↑W) h n} ((h:ℝ)*d-ε) ∨
        (∀ᶠ n in atTop, (Hits (B ∪ ↑W) h n ↔ Allows A h M (n % M)) ∧
          (Hits A h n ↔ Allows A h M (n % M)))
  fail_if_success
    have _changed : _target := finite_enrichment _κ A _hh _hd _he
  let _target : Prop := let M := commonMod (cutoffLoss h ε)
    ∃ W : Finset ℕ, W.card ≤ M*(h+1) ∧ (↑W : Set ℕ) ⊆ A ∧
      ∀ B : Set ℕ, B ⊆ A → Lower B d →
        Lower {n | Hits (B ∪ ↑W) h n} ((h:ℝ)*d-ε) ∨
        (∀ᶠ n in atTop, (Hits (B ∪ ↑W) h n ↔ Allows A h M (n % M)) ∧
          (Hits A h n ↔ Allows A h M (n % M)))
  fail_if_success
    have _changed : _target := finite_enrichment _κ A _hh _hd _he
  let _target : Prop := let M := commonMod (cutoffLoss h ε)
    ∃ W : Finset ℕ, W.card ≤ M*h ∧ (↑W : Set ℕ) ⊆ A ∧
      ∃ B : Set ℕ, B ⊆ A → Lower B d →
        Lower {n | Hits (B ∪ ↑W) h n} ((h:ℝ)*d-ε) ∨
        (∀ᶠ n in atTop, (Hits (B ∪ ↑W) h n ↔ Allows A h M (n % M)) ∧
          (Hits A h n ↔ Allows A h M (n % M)))
  fail_if_success
    have _changed : _target := finite_enrichment _κ A _hh _hd _he
  let _target : Prop := let M := commonMod (cutoffLoss h ε)
    ∃ W : Finset ℕ, W.card ≤ M*h ∧ (↑W : Set ℕ) ⊆ A ∧
      ∀ B : Set ℕ, B ⊆ A → Lower B d →
        Lower {n | Hits (B ∪ ↑W) h n} ((h:ℝ)*d) ∨
        (∀ᶠ n in atTop, (Hits (B ∪ ↑W) h n ↔ Allows A h M (n % M)) ∧
          (Hits A h n ↔ Allows A h M (n % M)))
  fail_if_success
    have _changed : _target := finite_enrichment _κ A _hh _hd _he
  let _target : Prop := let M := commonMod (cutoffLoss h ε)
    ∃ W : Finset ℕ, W.card ≤ M*h ∧ (↑W : Set ℕ) ⊆ A ∧
      ∀ B : Set ℕ, B ⊆ A → Lower B d →
        Lower {n | Hits (B ∩ ↑W) h n} ((h:ℝ)*d-ε) ∨
        (∀ᶠ n in atTop, (Hits (B ∪ ↑W) h n ↔ Allows A h M (n % M)) ∧
          (Hits A h n ↔ Allows A h M (n % M)))
  fail_if_success
    have _changed : _target := finite_enrichment _κ A _hh _hd _he
  let _target : Prop := let M := commonMod (cutoffLoss h ε)
    ∃ W : Finset ℕ, W.card ≤ M*h ∧ (↑W : Set ℕ) ⊆ A ∧
      ∀ B : Set ℕ, B ⊆ A → Lower B d →
        Lower {n | Hits (B ∪ ↑W) h n} ((h:ℝ)*d-ε) ∨
        (∀ᶠ n in atTop, (Hits (B ∪ ↑W) h n ↔ Allows B h M (n % M)) ∧
          (Hits A h n ↔ Allows A h M (n % M)))
  fail_if_success
    have _changed : _target := finite_enrichment _κ A _hh _hd _he
  trivial

example (I : Finset ℕ) (P : ℕ → Finset ℕ → Prop) (F : Finset (Finset ℕ)) (K d : ℕ)
    (_hp : ∀ i ∈ I, Probes.Persists (P i) K)
    (_sz : ∀ V ∈ F, V.card = d)
    (_bad : ∀ V ∈ F, ∃ i ∈ I, ¬ P i V)
    (_good : ∀ V ∈ F, ∀ S : Finset ℕ, S ⊂ V → ∀ i ∈ I, P i S) : True := by
  let _target : Prop := F.card < I.card * K ^ d
  fail_if_success
    have _changed : _target := Probes.obstruction_bound I P F K d _hp _sz _bad _good
  let _target : Prop := F.card ≤ K ^ d
  fail_if_success
    have _changed : _target := Probes.obstruction_bound I P F K d _hp _sz _bad _good
  let _target : Prop := F.card ≤ I.card * d ^ K
  fail_if_success
    have _changed : _target := Probes.obstruction_bound I P F K d _hp _sz _bad _good
  let _target : Prop := F.card ≤ I.card * K
  fail_if_success
    have _changed : _target := Probes.obstruction_bound I P F K d _hp _sz _bad _good
  let _target : Prop := I.card ≤ F.card * K ^ d
  fail_if_success
    have _changed : _target := Probes.obstruction_bound I P F K d _hp _sz _bad _good
  let _target : Prop := F.card ≤ I.card * K ^ (d+1)
  fail_if_success
    have _changed : _target := Probes.obstruction_bound I P F K d _hp _sz _bad _good
  trivial

set_option maxHeartbeats 3200000 in
example (A : Set ℕ) (_ho : ∃ h, HasOrder A h) : True := by
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∀ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∃ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 1 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 1 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∧ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → x ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A (h-1) p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ q ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a < c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a ≤ x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 2 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∈ c
  fail_if_success
    have _changed : _target := audit_intervals A _ho
  trivial

example : True := by
  let _target : Prop := basisOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^3} = 4 ∧
    4 < restrictedOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} ∧
    ¬ Trades.SparseRule {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 4
  fail_if_success
    have _changed : _target := audit_square_case
  let _target : Prop := basisOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} = 3 ∧
    4 < restrictedOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} ∧
    ¬ Trades.SparseRule {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 4
  fail_if_success
    have _changed : _target := audit_square_case
  let _target : Prop := basisOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} = 4 ∧
    4 = restrictedOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} ∧
    ¬ Trades.SparseRule {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 4
  fail_if_success
    have _changed : _target := audit_square_case
  let _target : Prop := basisOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} = 4 ∧
    4 < restrictedOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} ∧
    Trades.SparseRule {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 4
  fail_if_success
    have _changed : _target := audit_square_case
  let _target : Prop := basisOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} = 4 ∧
    4 < restrictedOrder {x | ∃ t : ℕ, 0 < t ∧ x = t^2} ∧
    ¬ Trades.SparseRule {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 5
  fail_if_success
    have _changed : _target := audit_square_case
  trivial

example {B : ℤ} {w u L : ℕ}
    (_hs : (0 < B ∧ w % 4 = 3) ∨ (B < 0 ∧ w % 4 = 1))
    (_hL : 0 < L) (k₀ N : ℕ) : True := by
  let _target : Prop := ∃ k : ℕ, N ≤ k ∧ k ≡ k₀ [MOD L] ∧ ∃ x y : ℤ, (2:ℤ)^u * w * 4^k+B = x^2+y^2
  fail_if_success
    have _changed : _target := Quadratic.binary_escape (u := u) _hs _hL k₀ N
  let _target : Prop := ∃ k : ℕ, N ≤ k ∧ k ≡ k₀ [MOD L] ∧ ¬ ∃ x y : ℤ, (2:ℤ)^u * w * 3^k+B = x^2+y^2
  fail_if_success
    have _changed : _target := Quadratic.binary_escape (u := u) _hs _hL k₀ N
  trivial

example {l : ℕ} (_hl : Nat.Prime l) (_hc : l%12=1)
    {X Y Z : ℤ} (_hx : X%12=5) (_hy : Y%12=5) (_hz : Z%12=5) : True := by
  let _target : Prop := X^2+Y^2+Z^2 ≠ 2*(l:ℤ)^2
  fail_if_success
    have _changed : _target := Quadratic.haensch_kane_one _hl _hc _hx _hy _hz
  trivial

example {l : ℕ} (_hl : Nat.Prime l) (_hc : l%12=7)
    {X Y Z : ℤ} (_hx : X%12=1) (_hy : Y%12=1) (_hz : Z%12=1) : True := by
  let _target : Prop := X^2+Y^2+Z^2 = 3*(l:ℤ)^2
  fail_if_success
    have _changed : _target := Quadratic.haensch_kane_seven _hl _hc _hx _hy _hz
  trivial

set_option maxHeartbeats 4600000 in
example (A : Set ℕ) (_ho : ∃ h, HasOrder A h) (h : ℕ) : True := by
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∀ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ alphabet A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 1 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 1 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∧ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∃ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A h p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → q ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∧ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a ≤ x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 2) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → x ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A (h+1) p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ q ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∉ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ N : ℕ, ∀ a ∈ A, 0 < a → ∀ c : Multiset ℕ, c.card + 2 = h →
          (∀ x ∈ c, x ∈ alphabet A) → (N ≤ a ∨ ∃ x ∈ c, N ≤ x) →
          (∀ p q, Trades.Primitive A (h-1) p q → p ≤ a ::ₘ c →
            ¬ (Trades.First (a ::ₘ c) p q ∨ Trades.Second (a ::ₘ c) p q)) →
          (∀ x, a < x → (Trades.pair a + c).count x ≤ 1) →
          (∀ x y, properPair A a x y → y ∈ c) →
          ∃ p q, Trades.Primitive A h p q ∧ a ∈ p ∧ p - Trades.pair a ≤ c ∧
            ∀ x ∈ q, a < x → q.count x ≤ 1 ∧ x ∈ c
  fail_if_success
    have _changed : _target := audit_linear A _ho
  let _target : Prop := Set.BijOn (fun e : Multiset ℕ × ℕ => e.1.sum)
      {e | Word A h e.1 ∧ Trades.Retain A h e.1 ∧ 1 < e.2 ∧
        1 < e.1.count e.2 ∧ Trades.Above e.1 e.2}
      (ordSumset A h \ resSumset A h)
  fail_if_success
    have _changed : _target := audit_survivors A h
  let _target : Prop := Set.BijOn (fun e : Multiset ℕ × ℕ => e.1.sum)
      {e | Word A h e.1 ∧ Trades.Retain A h e.1 ∧ 0 < e.2 ∧
        0 < e.1.count e.2 ∧ Trades.Above e.1 e.2}
      (ordSumset A h \ resSumset A h)
  fail_if_success
    have _changed : _target := audit_survivors A h
  let _target : Prop := Set.BijOn (fun e : Multiset ℕ × ℕ => e.1.sum)
      {e | Word A h e.1 ∧ Trades.Retain A h e.1 ∧ 0 < e.2 ∧
        1 < e.1.count e.2 ∧ Trades.Above e.1 e.2}
      (resSumset A h \ resSumset A h)
  fail_if_success
    have _changed : _target := audit_survivors A h
  let _target : Prop := Set.BijOn (fun e : Multiset ℕ × ℕ => e.1.sum)
      {e | Word A h e.1 ∧ Trades.Retain A h e.1 ∧ 0 < e.2 ∧
        1 < e.1.count e.2 ∧ Trades.Above e.1 e.2}
      (ordSumset A h \ resSumset A (h-1))
  fail_if_success
    have _changed : _target := audit_survivors A h
  trivial

example (A : Set ℕ) (r N : ℕ) (I : Finset (Multiset ℕ × ℕ))
    (_hI : ∀ e ∈ I, Word A r e.1 ∧ Trades.Retain A r e.1 ∧ (∀ x ∈ e.1, x ≤ N) ∧ e.2 ∈ e.1) : True := by
  let _target : Prop := I.card < r*(r*N+1)
  fail_if_success
    have _changed : _target := audit_size A r N I _hI
  let _target : Prop := I.card ≤ r*(r*N)
  fail_if_success
    have _changed : _target := audit_size A r N I _hI
  let _target : Prop := I.card ≤ (r*N+1)
  fail_if_success
    have _changed : _target := audit_size A r N I _hI
  let _target : Prop := I.card ≥ r*(r*N+1)
  fail_if_success
    have _changed : _target := audit_size A r N I _hI
  trivial

set_option maxHeartbeats 2400000 in
example (A : Set ℕ) (_ho : ∃ h, HasOrder A h) (h : ℕ) (P : Polynomial ℚ) : True := by
  let _target : Prop := basisOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A h, 0 < P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A →
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A h, 0 < P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∀ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A h, 0 < P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h < t) ∧
        ∃ P ∈ Dilations.multipliers A h, 0 < P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∀ P ∈ Dilations.multipliers A h, 0 < P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A h, 1 < P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A h, 0 ≤ P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A h, 0 < P.natDegree ∧
          P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A h, 0 < P.natDegree ∧
          Polynomial.derivative (Polynomial.derivative P) ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A (h+1), 0 < P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∉ Dilations.multipliers A h, 0 < P.natDegree ∧
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ P ∈ Dilations.multipliers A h, 0 < P.natDegree ∨
          Polynomial.derivative P ∈ Dilations.multipliers A h
  fail_if_success
    have _changed : _target := audit_differential A _ho
  let _target : Prop := HasOrder A h ↔
      ∃ a ∈ A, 0 < a ∧ ∀ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+1)) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h →
      ∃ a ∈ A, 0 < a ∧ ∀ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+1)) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∃ a ∉ A, 0 < a ∧ ∀ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+1)) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∃ a ∈ A, 1 < a ∧ ∀ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+1)) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∃ a ∈ A, 0 < a ∧ ∃ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+1)) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∃ a ∈ A, 0 < a ∧ ∀ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+2)) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∃ a ∈ A, 0 < a ∧ ∀ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ a) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∃ a ∈ A, 0 < a ∧ ∀ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a - Polynomial.X ^ (a+1)) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∃ a ∈ A, 0 < a ∧ ∀ p ∈ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+1)) + p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∃ a ∈ A, 0 < a ∧ ∀ p ∉ Dilations.frame A h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+1)) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∃ a ∈ A, 0 < a ∧ ∀ p ∈ Dilations.frame (A ∪ {1}) h,
        (Polynomial.X ^ a + Polynomial.X ^ (a+1)) * p ∈ Dilations.frame A h
  fail_if_success
    have _changed : _target := audit_binomial A h
  let _target : Prop := HasRestrictedOrder A (h+1) ↔
      ∀ᶠ k : ℕ in atTop, 3 * 2^k < 4 * (Dilations.degrees A h (2^k)).card
  fail_if_success
    have _changed : _target := audit_grid A h
  let _target : Prop := HasOrder A h ↔
      ∀ᶠ k : ℕ in atTop, 3 * 2^k < 4 * (Dilations.degrees A h (2^k)).card
  fail_if_success
    have _changed : _target := audit_grid A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∀ᶠ k : ℕ in atTop, 2 * 2^k < 4 * (Dilations.degrees A h (2^k)).card
  fail_if_success
    have _changed : _target := audit_grid A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∀ᶠ k : ℕ in atTop, 3 * 2^k < 5 * (Dilations.degrees A h (2^k)).card
  fail_if_success
    have _changed : _target := audit_grid A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∀ᶠ k : ℕ in atTop, 3 * 2^k ≤ 4 * (Dilations.degrees A h (2^k)).card
  fail_if_success
    have _changed : _target := audit_grid A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∀ᶠ k : ℕ in atTop, 3 * 2^k > 4 * (Dilations.degrees A h (2^k)).card
  fail_if_success
    have _changed : _target := audit_grid A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∀ᶠ k : ℕ in atTop, 3 * 2^k < 4 * (Dilations.degrees A h (2^k+1)).card
  fail_if_success
    have _changed : _target := audit_grid A h
  let _target : Prop := HasRestrictedOrder A h ↔
      ∀ᶠ k : ℕ in atTop, 3 * 2^k < 4 * (Dilations.degrees A (h+1) (2^k)).card
  fail_if_success
    have _changed : _target := audit_grid A h
  let _target : Prop := P ∈ Dilations.multipliers {x | ∃ t : ℕ, 1 < t ∧ x = t^2} 4 ↔
      ∃ q : ℚ, P = Polynomial.C q
  fail_if_success
    have _changed : _target := audit_square_algebra P
  let _target : Prop := P ∈ Dilations.multipliers {x | ∃ t : ℕ, 0 < t ∧ x = t^3} 4 ↔
      ∃ q : ℚ, P = Polynomial.C q
  fail_if_success
    have _changed : _target := audit_square_algebra P
  let _target : Prop := P ∈ Dilations.multipliers {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 5 ↔
      ∃ q : ℚ, P = Polynomial.C q
  fail_if_success
    have _changed : _target := audit_square_algebra P
  let _target : Prop := P ∉ Dilations.multipliers {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 4 ↔
      ∃ q : ℚ, P = Polynomial.C q
  fail_if_success
    have _changed : _target := audit_square_algebra P
  let _target : Prop := P ∈ Dilations.multipliers {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 4 ↔
      ∀ q : ℚ, P = Polynomial.C q
  fail_if_success
    have _changed : _target := audit_square_algebra P
  let _target : Prop := P ∈ Dilations.multipliers {x | ∃ t : ℕ, 0 < t ∧ x = t^2} 4 ↔
      ∃ q : ℚ, P ≠ Polynomial.C q
  fail_if_success
    have _changed : _target := audit_square_algebra P
  trivial

example : True := by
  let _target : Prop := Rank.DifferenceOmega Rank.equalOrder ∧
    ∃ A : Set Rank.Tape, Rank.DifferenceOmega A → ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      ∀ x, x ∈ A ↔ (∃ h, HasOrder (toSet (f x)) h) ∧
        restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_rank
  let _target : Prop := Rank.DifferenceOmega Rank.equalOrder ∧
    ∀ A : Set Rank.Tape, Rank.DifferenceOmega A → ∀ f : Rank.Tape → Rank.Tape, Continuous f ∧
      ∀ x, x ∈ A ↔ (∃ h, HasOrder (toSet (f x)) h) ∧
        restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_rank
  let _target : Prop := Rank.DifferenceOmega Rank.equalOrder ∧
    ∀ A : Set Rank.Tape, Rank.DifferenceOmega A → ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      ∃ x, x ∈ A ↔ (∃ h, HasOrder (toSet (f x)) h) ∧
        restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_rank
  let _target : Prop := Rank.DifferenceOmega Rank.equalOrder ∧
    ∀ A : Set Rank.Tape, Rank.DifferenceOmega A → ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      ∀ x, x ∈ A → (∃ h, HasOrder (toSet (f x)) h) ∧
        restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_rank
  let _target : Prop := Rank.DifferenceOmega Rank.equalOrder ∧
    ∀ A : Set Rank.Tape, Rank.DifferenceOmega A → ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      ∀ x, x ∈ A ↔ (∀ h, HasOrder (toSet (f x)) h) ∧
        restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_rank
  let _target : Prop := Rank.DifferenceOmega Rank.equalOrder ∧
    ∀ A : Set Rank.Tape, Rank.DifferenceOmega A → ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      ∀ x, x ∈ A ↔ (∃ h, HasRestrictedOrder (toSet (f x)) h) ∧
        restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_rank
  let _target : Prop := Rank.DifferenceOmega Rank.equalOrder ∧
    ∀ A : Set Rank.Tape, Rank.DifferenceOmega A → ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      ∀ x, x ∉ A ↔ (∃ h, HasOrder (toSet (f x)) h) ∧
        restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_rank
  let _target : Prop := Rank.DifferenceOmega Rank.equalOrder ∧
    ∀ A : Set Rank.Tape, Rank.DifferenceOmega A → ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      ∀ x, x ∈ A ↔ (∃ h, HasOrder (toSet (f x)) h) ∧
        basisOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_rank
  trivial

example {C : ℕ → Set Rank.Tape} (_hm : Monotone C)
    (_hf : ∀ i, Rank.Fsigma (C i)) {h : ℕ} (_hh : 2 ≤ h) : True := by
  let _target : Prop := ∀ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.firstEven C (2*h-3) = f ⁻¹' Rank.boundedEqual h ∧
      ∀ x, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+1)
  fail_if_success
    have _changed : _target := audit_finite _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.firstEven C (2*h-4) = f ⁻¹' Rank.boundedEqual h ∧
      ∀ x, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+1)
  fail_if_success
    have _changed : _target := audit_finite _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.firstEven C (2*h-2) = f ⁻¹' Rank.boundedEqual h ∧
      ∀ x, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+1)
  fail_if_success
    have _changed : _target := audit_finite _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.firstEven C (2*h-3) = f ⁻¹' Rank.boundedEqual h ∧
      ∀ x, HasRestrictedOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+1)
  fail_if_success
    have _changed : _target := audit_finite _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.firstEven C (2*h-3) = f ⁻¹' Rank.boundedEqual h ∧
      ∀ x, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+2)
  fail_if_success
    have _changed : _target := audit_finite _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.firstEven C (2*h-3) = f ⁻¹' Rank.boundedEqual h ∧
      ∀ x, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h)
  fail_if_success
    have _changed : _target := audit_finite _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.firstEven C (2*h-3) = f ⁻¹' Rank.boundedEqual (h-1) ∧
      ∀ x, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+1)
  fail_if_success
    have _changed : _target := audit_finite _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.dualEven C (2*h-3) = f ⁻¹' Rank.equalOrder ∧
      ∀ x, HasRestrictedOrder (toSet (f x)) h
  fail_if_success
    have _changed : _target := audit_dual _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.dualEven C (2*h-5) = f ⁻¹' Rank.equalOrder ∧
      ∀ x, HasRestrictedOrder (toSet (f x)) h
  fail_if_success
    have _changed : _target := audit_dual _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.firstEven C (2*h-4) = f ⁻¹' Rank.equalOrder ∧
      ∀ x, HasRestrictedOrder (toSet (f x)) h
  fail_if_success
    have _changed : _target := audit_dual _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.dualEven C (2*h-4) = f ⁻¹' Rank.equalOrder ∧
      ∃ x, HasRestrictedOrder (toSet (f x)) h
  fail_if_success
    have _changed : _target := audit_dual _hm _hf _hh
  let _target : Prop := ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧
      Rank.dualEven C (2*h-4) = f ⁻¹' Rank.equalOrder ∧
      ∀ x, HasOrder (toSet (f x)) h
  fail_if_success
    have _changed : _target := audit_dual _hm _hf _hh
  trivial

example (A : Set Rank.Tape) : True := by
  let _target : Prop := (Rank.DifferenceOmega A ∧ Rank.DifferenceOmega A) ↔
      ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∀ x, ∃ h, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_promise A
  let _target : Prop := (Rank.DifferenceOmega A ∨ Rank.DifferenceOmega Aᶜ) ↔
      ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∀ x, ∃ h, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_promise A
  let _target : Prop := (Rank.DifferenceOmega A ∧ Rank.DifferenceOmega Aᶜ) →
      ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∀ x, ∃ h, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_promise A
  let _target : Prop := (Rank.DifferenceOmega A ∧ Rank.DifferenceOmega Aᶜ) ↔
      ∀ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∀ x, ∃ h, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_promise A
  let _target : Prop := (Rank.DifferenceOmega A ∧ Rank.DifferenceOmega Aᶜ) ↔
      ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∃ x, ∃ h, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_promise A
  let _target : Prop := (Rank.DifferenceOmega A ∧ Rank.DifferenceOmega Aᶜ) ↔
      ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∃ h, ∀ x, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_promise A
  let _target : Prop := (Rank.DifferenceOmega A ∧ Rank.DifferenceOmega Aᶜ) ↔
      ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∀ x, ∃ h, HasRestrictedOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_promise A
  let _target : Prop := (Rank.DifferenceOmega A ∧ Rank.DifferenceOmega Aᶜ) ↔
      ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∀ x, ∃ h, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∉ A ↔ restrictedOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_promise A
  let _target : Prop := (Rank.DifferenceOmega A ∧ Rank.DifferenceOmega Aᶜ) ↔
      ∃ f : Rank.Tape → Rank.Tape, Continuous f ∧ (∀ x, ∃ h, HasOrder (toSet (f x)) h) ∧
        ∀ x, x ∈ A ↔ basisOrder (toSet (f x)) = basisOrder (toSet (f x))
  fail_if_success
    have _changed : _target := audit_promise A
  trivial
example : True := by
  let _target : Prop := ∀ (A : Set ℕ) (d : ℕ) (ho : ∃ h, HasOrder A h), basisOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ Overlap.reaches A h (h+d+1)
  fail_if_success
    have _changed : _target := audit_overlap
  let _target : Prop := ∀ (A : Set ℕ) (d : ℕ) (ho : ∃ h, HasOrder A h), restrictedOrder A = basisOrder A →
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ Overlap.reaches A h (h+d+1)
  fail_if_success
    have _changed : _target := audit_overlap
  let _target : Prop := ∀ (A : Set ℕ) (d : ℕ) (ho : ∃ h, HasOrder A h), restrictedOrder A = basisOrder A ↔
      ∀ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ Overlap.reaches A h (h+d+1)
  fail_if_success
    have _changed : _target := audit_overlap
  let _target : Prop := ∀ (A : Set ℕ) (d : ℕ) (ho : ∃ h, HasOrder A h), restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h < t) ∧ Overlap.reaches A h (h+d+1)
  fail_if_success
    have _changed : _target := audit_overlap
  let _target : Prop := ∀ (A : Set ℕ) (d : ℕ) (ho : ∃ h, HasOrder A h), restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ Overlap.perfect A h (h+d+1)
  fail_if_success
    have _changed : _target := audit_overlap
  let _target : Prop := ∀ (A : Set ℕ) (d : ℕ) (ho : ∃ h, HasOrder A h), restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ Overlap.reaches A h (h+d)
  fail_if_success
    have _changed : _target := audit_overlap
  let _target : Prop := ∀ (A : Set ℕ) (d : ℕ) (ho : ∃ h, HasOrder A h), restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ Overlap.reaches A h (d+1)
  fail_if_success
    have _changed : _target := audit_overlap
  let _target : Prop := ∀ (A : Set ℕ) (d : ℕ) (ho : ∃ h, HasOrder A h), restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ Overlap.reaches A (h+1) (h+d+1)
  fail_if_success
    have _changed : _target := audit_overlap
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (ho : HasOrder A h) (hk : 1 ≤ k), (HasRestrictedOrder A h ↔ Overlap.reaches A h k) ∧
      (Overlap.reaches A h k ↔ Overlap.perfect A h k)
  fail_if_success
    have _changed : _target := audit_upgrade
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (ho : HasOrder A (h+1)) (hk : 2 ≤ k), (HasRestrictedOrder A h ↔ Overlap.reaches A h k) ∧
      (Overlap.reaches A h k ↔ Overlap.perfect A h k)
  fail_if_success
    have _changed : _target := audit_upgrade
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (ho : HasOrder A h) (hk : 2 ≤ k), (HasRestrictedOrder A (h+1) ↔ Overlap.reaches A h k) ∧
      (Overlap.reaches A h k ↔ Overlap.perfect A h k)
  fail_if_success
    have _changed : _target := audit_upgrade
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (ho : HasOrder A h) (hk : 2 ≤ k), (HasRestrictedOrder A h ↔ Overlap.reaches A h k) ∧
      (Overlap.reaches A h k ↔ Overlap.perfect A h (k+1))
  fail_if_success
    have _changed : _target := audit_upgrade
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (ho : HasOrder A h) (hk : 2 ≤ k), (HasRestrictedOrder A h ↔ Overlap.reaches A k h) ∧
      (Overlap.reaches A h k ↔ Overlap.perfect A h k)
  fail_if_success
    have _changed : _target := audit_upgrade
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (ho : HasOrder A h) (hk : 2 ≤ k), (HasRestrictedOrder A h → Overlap.reaches A h k) ∧
      (Overlap.reaches A h k ↔ Overlap.perfect A h k)
  fail_if_success
    have _changed : _target := audit_upgrade
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (ho : HasOrder A h) (hk : 2 ≤ k), (HasRestrictedOrder A h ↔ Overlap.reaches A h k) ∨
      (Overlap.reaches A h k ↔ Overlap.perfect A h k)
  fail_if_success
    have _changed : _target := audit_upgrade
  let _target : Prop := ∀ (k : ℕ) (hk : 2 ≤ k) (m : Finset ℕ) (hm : 2*k ≤ m.card)
    (x t : ℕ → ℕ) (sid : Overlap.Strong x k) (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard k : Set (Finset ℕ))), ∀ i ∈ m, ∃ j, x j = t i
  fail_if_success
    have _changed : _target := audit_rigidity
  let _target : Prop := ∀ (k : ℕ) (hk : 1 ≤ k) (m : Finset ℕ) (hm : 2*k+1 ≤ m.card)
    (x t : ℕ → ℕ) (sid : Overlap.Strong x k) (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard k : Set (Finset ℕ))), ∀ i ∈ m, ∃ j, x j = t i
  fail_if_success
    have _changed : _target := audit_rigidity
  let _target : Prop := ∀ (k : ℕ) (hk : 2 ≤ k) (m : Finset ℕ) (hm : 2*k+1 ≤ m.card)
    (x t : ℕ → ℕ) (sid : Overlap.Strong t k) (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard k : Set (Finset ℕ))), ∀ i ∈ m, ∃ j, x j = t i
  fail_if_success
    have _changed : _target := audit_rigidity
  let _target : Prop := ∀ (k : ℕ) (hk : 2 ≤ k) (m : Finset ℕ) (hm : 2*k+1 ≤ m.card)
    (x t : ℕ → ℕ) (sid : Overlap.Strong x k) (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard k : Set (Finset ℕ))), ∃ i ∈ m, ∃ j, x j = t i
  fail_if_success
    have _changed : _target := audit_rigidity
  let _target : Prop := ∀ (k : ℕ) (hk : 2 ≤ k) (m : Finset ℕ) (hm : 2*k+1 ≤ m.card)
    (x t : ℕ → ℕ) (sid : Overlap.Strong x k) (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard k : Set (Finset ℕ))), ∀ i ∈ m, ∃ j, x j = 2*t i
  fail_if_success
    have _changed : _target := audit_rigidity
  let _target : Prop := ∀ (k : ℕ) (hk : 2 ≤ k) (m : Finset ℕ) (hm : 2*k+1 ≤ m.card)
    (x t : ℕ → ℕ) (sid : Overlap.Strong x k) (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card ≤ k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard k : Set (Finset ℕ))), ∀ i ∈ m, ∃ j, x j = t i
  fail_if_success
    have _changed : _target := audit_rigidity
  let _target : Prop := ∀ (k : ℕ) (hk : 2 ≤ k) (m : Finset ℕ) (hm : 2*k+1 ≤ m.card)
    (x t : ℕ → ℕ) (sid : Overlap.Strong x k) (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) ≤ ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard k : Set (Finset ℕ))), ∀ i ∈ m, ∃ j, x j = t i
  fail_if_success
    have _changed : _target := audit_rigidity
  let _target : Prop := ∀ (k : ℕ) (hk : 2 ≤ k) (m : Finset ℕ) (hm : 2*k+1 ≤ m.card)
    (x t : ℕ → ℕ) (sid : Overlap.Strong x k) (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ m.powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ m.powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j)
    (inj : Set.InjOn φ (m.powersetCard (k+1) : Set (Finset ℕ))), ∀ i ∈ m, ∃ j, x j = t i
  fail_if_success
    have _changed : _target := audit_rigidity
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (hk : 1 ≤ k)
    (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h), ∃ R P, Overlap.Flower A h R P Set.univ ∧ Overlap.Strong (Overlap.mass R P) k ∧
      ∀ i : ℕ, ¬ ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧
        ∑ a ∈ S, a = Overlap.mass R P i
  fail_if_success
    have _changed : _target := audit_extract
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (hk : 2 ≤ k)
    (ho : HasOrder A (h+1)) (hr : ¬ HasRestrictedOrder A h), ∃ R P, Overlap.Flower A h R P Set.univ ∧ Overlap.Strong (Overlap.mass R P) k ∧
      ∀ i : ℕ, ¬ ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧
        ∑ a ∈ S, a = Overlap.mass R P i
  fail_if_success
    have _changed : _target := audit_extract
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (hk : 2 ≤ k)
    (ho : HasOrder A h) (hr : HasRestrictedOrder A h), ∃ R P, Overlap.Flower A h R P Set.univ ∧ Overlap.Strong (Overlap.mass R P) k ∧
      ∀ i : ℕ, ¬ ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧
        ∑ a ∈ S, a = Overlap.mass R P i
  fail_if_success
    have _changed : _target := audit_extract
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (hk : 2 ≤ k)
    (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h), ∃ R P, Overlap.Flower A (h-1) R P Set.univ ∧ Overlap.Strong (Overlap.mass R P) k ∧
      ∀ i : ℕ, ¬ ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧
        ∑ a ∈ S, a = Overlap.mass R P i
  fail_if_success
    have _changed : _target := audit_extract
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (hk : 2 ≤ k)
    (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h), ∃ R P, Overlap.Flower A h R P Set.univ ∧ Overlap.Strong (Overlap.mass R P) (k+1) ∧
      ∀ i : ℕ, ¬ ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧
        ∑ a ∈ S, a = Overlap.mass R P i
  fail_if_success
    have _changed : _target := audit_extract
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (hk : 2 ≤ k)
    (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h), ∃ R P, Overlap.Flower A h R P Set.univ ∧ Overlap.Strong (Overlap.mass R P) k ∧
      ∀ i : ℕ, ¬ ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h+1 ∧
        ∑ a ∈ S, a = Overlap.mass R P i
  fail_if_success
    have _changed : _target := audit_extract
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ) (hk : 2 ≤ k)
    (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h), ∃ R P, Overlap.Flower A h R P Set.univ ∧ Overlap.Strong (Overlap.mass R P) k ∧
      ∀ i : ℕ, ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ A) ∧ S.card ≤ h ∧
        ∑ a ∈ S, a = Overlap.mass R P i
  fail_if_success
    have _changed : _target := audit_extract
  trivial

set_option maxHeartbeats 2400000 in
example : True := by
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    True → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → Monotone d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 ≤ k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ True ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 5) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card ≤ (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (∅ : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∀ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 5 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) ≤ ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k →
    2*k+1 ≤ J.card → B ⊆ J → 2*B.card ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    G ⊆ J.powersetCard k →
    2 * (2*k+1).choose k * ((J.powersetCard k) \ G).card < (J.powersetCard k).card →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) ≡ (∑ i ∈ e, (Y i).sum) [MOD 4*4^(I.sup d)]) →
    ∃ E ∈ G, E ⊆ J \ B ∧ 4 * (∑ i ∈ φ E, 3*4^(d i)) < 4*4^(I.sup d) ∧
      (∑ j ∈ φ E, 3*4^(d j)) + 4*4^(I.sup d) < ∑ j ∈ E, (Y j).sum
  fail_if_success
    have _changed : _target := audit_scales_dial
  let _target : Prop := ∀ (A : Set ℕ) (r : ℕ) (S : Multiset ℕ),
    Aligned A → 4^r ∈ A → (∀ a ∈ S, a ∈ A) → S.Nodup → S.card ≤ 4 →
    S.sum ≡ 3*4^r [MOD 4*4^r] → 16*4^r ≤ S.sum
  fail_if_success
    have _changed : _target := audit_scales_places
  let _target : Prop := ∀ (A : Set ℕ) (r : ℕ) (S : Multiset ℕ),
    Aligned A → 4^r ∈ A → (∀ a ∈ S, a ∈ A) → True → S.card ≤ 4 →
    S.sum ≡ 3*4^r [MOD 4*4^r] → 15*4^r ≤ S.sum
  fail_if_success
    have _changed : _target := audit_scales_places
  let _target : Prop := ∀ (A : Set ℕ) (r : ℕ) (S : Multiset ℕ),
    Aligned A → 4^r ∈ A → (∀ a ∈ S, a ∈ A) → S.Nodup → S.card ≤ 4 →
    S.sum ≡ 4*4^r [MOD 4*4^r] → 15*4^r ≤ S.sum
  fail_if_success
    have _changed : _target := audit_scales_places
  let _target : Prop := ∀ (A : Set ℕ) (r : ℕ) (S : Multiset ℕ),
    Aligned A → 4^r ∈ A → (∀ a ∈ S, a ∈ A) → S.Nodup → S.card ≤ 5 →
    S.sum ≡ 3*4^r [MOD 4*4^r] → 15*4^r ≤ S.sum
  fail_if_success
    have _changed : _target := audit_scales_places
  let _target : Prop := ∀ (A : Set ℕ) (k : ℕ), True → HasOrder A 4 → 0 < k → ¬ reaches A 4 k
  fail_if_success
    have _changed : _target := audit_scales_negative
  let _target : Prop := ∀ (A : Set ℕ) (k : ℕ), Aligned A → HasOrder A 5 → 0 < k → ¬ reaches A 4 k
  fail_if_success
    have _changed : _target := audit_scales_negative
  let _target : Prop := ∀ (A : Set ℕ) (k : ℕ), Aligned A → HasOrder A 4 → 0 ≤ k → ¬ reaches A 4 k
  fail_if_success
    have _changed : _target := audit_scales_negative
  let _target : Prop := ∀ (A : Set ℕ) (k : ℕ), Aligned A → HasOrder A 4 → 0 < k → reaches A 4 k
  fail_if_success
    have _changed : _target := audit_scales_negative
  let _target : Prop := ∀ (A : Set ℕ) (k : ℕ), Aligned A → HasOrder A 4 → 0 < k → ¬ reaches A 5 k
  fail_if_success
    have _changed : _target := audit_scales_negative
  let _target : Prop := ∀ k : ℕ, 0 < k → ¬ reaches {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^3} 4 k
  fail_if_success
    have _changed : _target := audit_scales_squares
  let _target : Prop := ∀ k : ℕ, 0 < k → ¬ reaches {a : ℕ | ∃ n : ℕ, 0 ≤ n ∧ a = n^2} 4 k
  fail_if_success
    have _changed : _target := audit_scales_squares
  let _target : Prop := ∀ k : ℕ, 0 < k → ¬ reaches {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 5 k
  fail_if_success
    have _changed : _target := audit_scales_squares
  let _target : Prop := ∀ b : ℕ, HasOrder (shifted b) 3 ∧
    (∀ t, HasOrder (shifted b) t → 4 ≤ t) ∧
    ∀ k : ℕ, 0 < k → ¬ reaches (shifted b) 4 k
  fail_if_success
    have _changed : _target := audit_scales_shifted
  let _target : Prop := ∀ b : ℕ, HasOrder (shifted b) 4 ∧
    (∀ t, HasOrder (shifted b) t → 5 ≤ t) ∧
    ∀ k : ℕ, 0 < k → ¬ reaches (shifted b) 4 k
  fail_if_success
    have _changed : _target := audit_scales_shifted
  let _target : Prop := ∀ b : ℕ, HasOrder (shifted b) 4 ∧
    (∀ t, HasOrder (shifted b) t → 4 ≤ t) ∧
    ∀ k : ℕ, 0 < k → reaches (shifted b) 4 k
  fail_if_success
    have _changed : _target := audit_scales_shifted
  let _target : Prop := ∀ b : ℕ, HasOrder (shifted b) 4 ∧
    (∀ t, HasOrder (shifted b) t → 4 ≤ t) ∧
    ∀ k : ℕ, 0 ≤ k → ¬ reaches (shifted b) 4 k
  fail_if_success
    have _changed : _target := audit_scales_shifted
  trivial

set_option maxHeartbeats 2400000 in
example : True := by
  let _target : Prop := ∀ k : ℕ, 0 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      ∀ (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ),
      Strong x k → (∀ e ∈ T, (φ e).card = k) →
      (∀ e ∈ T, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
      Set.InjOn φ (T : Set (Finset ℕ)) →
      ∃ e ∈ T, ∃ u ∈ φ e, x u = t 0
  fail_if_success
    have _changed : _target := audit_stencil_detector
  let _target : Prop := ∀ k : ℕ, 0 < k →
    ∃ T ⊆ (Finset.range (2*k)).powersetCard k, T.card ≤ 5*k ∧
      ∀ (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ),
      Strong x k → (∀ e ∈ T, (φ e).card = k) →
      (∀ e ∈ T, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
      Set.InjOn φ (T : Set (Finset ℕ)) →
      ∃ e ∈ T, ∃ u ∈ φ e, x u = t 0
  fail_if_success
    have _changed : _target := audit_stencil_detector
  let _target : Prop := ∀ k : ℕ, 0 < k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ k+1 ∧
      ∀ (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ),
      Strong x k → (∀ e ∈ T, (φ e).card = k) →
      (∀ e ∈ T, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
      Set.InjOn φ (T : Set (Finset ℕ)) →
      ∃ e ∈ T, ∃ u ∈ φ e, x u = t 0
  fail_if_success
    have _changed : _target := audit_stencil_detector
  let _target : Prop := ∀ k : ℕ, 0 < k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      ∀ (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ),
      True → (∀ e ∈ T, (φ e).card = k) →
      (∀ e ∈ T, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
      Set.InjOn φ (T : Set (Finset ℕ)) →
      ∃ e ∈ T, ∃ u ∈ φ e, x u = t 0
  fail_if_success
    have _changed : _target := audit_stencil_detector
  let _target : Prop := ∀ k : ℕ, 0 < k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      ∀ (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ),
      Strong x k → (∀ e ∈ T, (φ e).card ≤ k) →
      (∀ e ∈ T, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
      Set.InjOn φ (T : Set (Finset ℕ)) →
      ∃ e ∈ T, ∃ u ∈ φ e, x u = t 0
  fail_if_success
    have _changed : _target := audit_stencil_detector
  let _target : Prop := ∀ k : ℕ, 0 < k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      ∀ (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ),
      Strong x k → (∀ e ∈ T, (φ e).card = k) →
      (∀ e ∈ T, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
      True →
      ∃ e ∈ T, ∃ u ∈ φ e, x u = t 0
  fail_if_success
    have _changed : _target := audit_stencil_detector
  let _target : Prop := ∀ k : ℕ, 0 < k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      ∀ (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ),
      Strong x k → (∀ e ∈ T, (φ e).card = k) →
      (∀ e ∈ T, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
      Set.InjOn φ (T : Set (Finset ℕ)) →
      ∃ e ∈ T, ∃ u ∈ φ e, x u = t 1
  fail_if_success
    have _changed : _target := audit_stencil_detector
  let _target : Prop := ∀ (k : ℕ) (T : Finset (Finset ℕ)), 1 ≤ k → T.card ≤ k+1 →
    (∀ e ∈ T, e.card = k) → ∃ t φ, Patch T k (fun j => k * (4*k)^j) t φ ∧
      ∀ i j, k * (4*k)^j ≠ t i
  fail_if_success
    have _changed : _target := audit_stencil_lower
  let _target : Prop := ∀ (k : ℕ) (T : Finset (Finset ℕ)), 2 ≤ k → T.card ≤ k+2 →
    (∀ e ∈ T, e.card = k) → ∃ t φ, Patch T k (fun j => k * (4*k)^j) t φ ∧
      ∀ i j, k * (4*k)^j ≠ t i
  fail_if_success
    have _changed : _target := audit_stencil_lower
  let _target : Prop := ∀ (k : ℕ) (T : Finset (Finset ℕ)), 2 ≤ k → T.card ≤ k+1 →
    (∀ e ∈ T, e.card ≤ k) → ∃ t φ, Patch T k (fun j => k * (4*k)^j) t φ ∧
      ∀ i j, k * (4*k)^j ≠ t i
  fail_if_success
    have _changed : _target := audit_stencil_lower
  let _target : Prop := ∀ (k : ℕ) (T : Finset (Finset ℕ)), 2 ≤ k → T.card ≤ k+1 →
    (∀ e ∈ T, e.card = k) → ∃ t φ, Patch T k (fun j => (4*k)^j) t φ ∧
      ∀ i j, k * (4*k)^j ≠ t i
  fail_if_success
    have _changed : _target := audit_stencil_lower
  let _target : Prop := ∀ (k : ℕ) (T : Finset (Finset ℕ)), 2 ≤ k → T.card ≤ k+1 →
    (∀ e ∈ T, e.card = k) → ∃ t φ, Patch T k (fun j => k * (4*k)^j) t φ ∧
      ∀ i j, k * (4*k)^j = t i
  fail_if_success
    have _changed : _target := audit_stencil_lower
  let _target : Prop := ∀ (k : ℕ) (J L : Finset ℕ) (G : Finset (Finset ℕ))
    (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ), 0 ≤ k → 2*k+1 ≤ J.card →
    Strong x k → (∀ e ∈ G, (φ e).card = k) →
    (∀ e ∈ G, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
    Set.InjOn φ (G : Set (Finset ℕ)) → L ⊆ J →
    (∀ i ∈ L, ∀ e ∈ G, ∀ u ∈ φ e, x u ≠ t i) →
    L.card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_fraction
  let _target : Prop := ∀ (k : ℕ) (J L : Finset ℕ) (G : Finset (Finset ℕ))
    (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ), 0 < k → 2*k ≤ J.card →
    Strong x k → (∀ e ∈ G, (φ e).card = k) →
    (∀ e ∈ G, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
    Set.InjOn φ (G : Set (Finset ℕ)) → L ⊆ J →
    (∀ i ∈ L, ∀ e ∈ G, ∀ u ∈ φ e, x u ≠ t i) →
    L.card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_fraction
  let _target : Prop := ∀ (k : ℕ) (J L : Finset ℕ) (G : Finset (Finset ℕ))
    (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ), 0 < k → 2*k+1 ≤ J.card →
    True → (∀ e ∈ G, (φ e).card = k) →
    (∀ e ∈ G, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
    Set.InjOn φ (G : Set (Finset ℕ)) → L ⊆ J →
    (∀ i ∈ L, ∀ e ∈ G, ∀ u ∈ φ e, x u ≠ t i) →
    L.card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_fraction
  let _target : Prop := ∀ (k : ℕ) (J L : Finset ℕ) (G : Finset (Finset ℕ))
    (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ), 0 < k → 2*k+1 ≤ J.card →
    Strong x k → (∀ e ∈ G, (φ e).card = k) →
    (∀ e ∈ G, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
    Set.InjOn φ (G : Set (Finset ℕ)) → True →
    (∀ i ∈ L, ∀ e ∈ G, ∀ u ∈ φ e, x u ≠ t i) →
    L.card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_fraction
  let _target : Prop := ∀ (k : ℕ) (J L : Finset ℕ) (G : Finset (Finset ℕ))
    (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ), 0 < k → 2*k+1 ≤ J.card →
    Strong x k → (∀ e ∈ G, (φ e).card = k) →
    (∀ e ∈ G, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
    Set.InjOn φ (G : Set (Finset ℕ)) → L ⊆ J →
    (∀ i ∈ L, ∀ e ∈ G, ∀ u ∈ φ e, x u = t i) →
    L.card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_fraction
  let _target : Prop := ∀ (k : ℕ) (J L : Finset ℕ) (G : Finset (Finset ℕ))
    (x t : ℕ → ℕ) (φ : Finset ℕ → Finset ℕ), 0 < k → 2*k+1 ≤ J.card →
    Strong x k → (∀ e ∈ G, (φ e).card = k) →
    (∀ e ∈ G, (∑ i ∈ φ e, x i) = ∑ j ∈ e, t j) →
    Set.InjOn φ (G : Set (Finset ℕ)) → L ⊆ J →
    (∀ i ∈ L, ∀ e ∈ G, ∀ u ∈ φ e, x u ≠ t i) →
    L.card * (J.powersetCard k).card ≤ 4*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_fraction
  let _target : Prop := ∀ k : ℕ, 0 < k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h : ℕ, HasOrder A h →
      (HasRestrictedOrder A h ↔ finite_test A h k T) ∧
      (finite_test A h k T ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_single
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h : ℕ, HasOrder A h →
      (HasRestrictedOrder A h ↔ finite_test A h k T) ∧
      (finite_test A h k T ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_single
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ k+1 ∧
    ∀ A : Set ℕ, ∀ h : ℕ, HasOrder A h →
      (HasRestrictedOrder A h ↔ finite_test A h k T) ∧
      (finite_test A h k T ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_single
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h : ℕ, True →
      (HasRestrictedOrder A h ↔ finite_test A h k T) ∧
      (finite_test A h k T ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_single
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h : ℕ, HasOrder A h →
      (HasRestrictedOrder A (h+1) ↔ finite_test A h k T) ∧
      (finite_test A h k T ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_single
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h : ℕ, HasOrder A h →
      (HasRestrictedOrder A h ↔ finite_test A h k T) ∧
      (finite_test A h k T ↔ infinite_test A h (k+1) T)
  fail_if_success
    have _changed : _target := audit_stencil_single
  let _target : Prop := ∀ (A : Set ℕ) (h d : ℕ), True → (∀ t, HasOrder A t → h ≤ t) →
    let k := h + d + 1
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      (restrictedOrder A = basisOrder A ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_order
  let _target : Prop := ∀ (A : Set ℕ) (h d : ℕ), HasOrder A h → (∀ t, HasOrder A t → t ≤ h) →
    let k := h + d + 1
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      (restrictedOrder A = basisOrder A ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_order
  let _target : Prop := ∀ (A : Set ℕ) (h d : ℕ), HasOrder A h → (∀ t, HasOrder A t → h ≤ t) →
    let k := h + d
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      (restrictedOrder A = basisOrder A ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_order
  let _target : Prop := ∀ (A : Set ℕ) (h d : ℕ), HasOrder A h → (∀ t, HasOrder A t → h ≤ t) →
    let k := h + d + 1
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ k+1 ∧
      (restrictedOrder A = basisOrder A ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_order
  let _target : Prop := ∀ (A : Set ℕ) (h d : ℕ), HasOrder A h → (∀ t, HasOrder A t → h ≤ t) →
    let k := h + d + 1
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
      (restrictedOrder A < basisOrder A ↔ infinite_test A h k T)
  fail_if_success
    have _changed : _target := audit_stencil_order
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ), 0 < k → HasOrder A h →
    (HasRestrictedOrder A h ↔ budget_test A h k) ∧
    (budget_test A h k ↔ perfect A h k)
  fail_if_success
    have _changed : _target := audit_stencil_budget
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ), 2 ≤ k → True →
    (HasRestrictedOrder A h ↔ budget_test A h k) ∧
    (budget_test A h k ↔ perfect A h k)
  fail_if_success
    have _changed : _target := audit_stencil_budget
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ), 2 ≤ k → HasOrder A h →
    (HasRestrictedOrder A (h+1) ↔ budget_test A h k) ∧
    (budget_test A h k ↔ perfect A h k)
  fail_if_success
    have _changed : _target := audit_stencil_budget
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ), 2 ≤ k → HasOrder A h →
    (HasRestrictedOrder A h ↔ budget_test A h k) ∧
    (budget_test A h k ↔ perfect A h (k+1))
  fail_if_success
    have _changed : _target := audit_stencil_budget
  let _target : Prop := ∀ (h k : ℕ) (x : ℕ → ℕ) (Y : ℕ → Multiset ℕ) (J : Finset ℕ)
    (c : ℕ → Fin h) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    0 < k → 2*k ≤ J.card →
    5*k * ((J.powersetCard k) \ G).card * J.card +
    (∑ i ∈ J, offset Y c i) * (J.powersetCard k).card < J.card * (J.powersetCard k).card →
    Patch G k x (fun i => (Y i).sum) φ →
    ∃ i ∈ J, (Y i).Nodup ∧ ∃ e ∈ G, ∃ u ∈ φ e, x u = (Y i).sum
  fail_if_success
    have _changed : _target := audit_stencil_adaptive
  let _target : Prop := ∀ (h k : ℕ) (x : ℕ → ℕ) (Y : ℕ → Multiset ℕ) (J : Finset ℕ)
    (c : ℕ → Fin h) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    0 < k → 2*k+1 ≤ J.card →
    4*k * ((J.powersetCard k) \ G).card * J.card +
    (∑ i ∈ J, offset Y c i) * (J.powersetCard k).card < J.card * (J.powersetCard k).card →
    Patch G k x (fun i => (Y i).sum) φ →
    ∃ i ∈ J, (Y i).Nodup ∧ ∃ e ∈ G, ∃ u ∈ φ e, x u = (Y i).sum
  fail_if_success
    have _changed : _target := audit_stencil_adaptive
  let _target : Prop := ∀ (h k : ℕ) (x : ℕ → ℕ) (Y : ℕ → Multiset ℕ) (J : Finset ℕ)
    (c : ℕ → Fin h) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    0 < k → 2*k+1 ≤ J.card →
    5*k * ((J.powersetCard k) \ G).card * J.card +
    (∑ i ∈ J, offset Y c i) * (J.powersetCard k).card ≤ J.card * (J.powersetCard k).card →
    Patch G k x (fun i => (Y i).sum) φ →
    ∃ i ∈ J, (Y i).Nodup ∧ ∃ e ∈ G, ∃ u ∈ φ e, x u = (Y i).sum
  fail_if_success
    have _changed : _target := audit_stencil_adaptive
  let _target : Prop := ∀ (h k : ℕ) (x : ℕ → ℕ) (Y : ℕ → Multiset ℕ) (J : Finset ℕ)
    (c : ℕ → Fin h) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    0 < k → 2*k+1 ≤ J.card →
    5*k * ((J.powersetCard k) \ G).card * J.card +
    (∑ i ∈ J, 0) * (J.powersetCard k).card < J.card * (J.powersetCard k).card →
    Patch G k x (fun i => (Y i).sum) φ →
    ∃ i ∈ J, (Y i).Nodup ∧ ∃ e ∈ G, ∃ u ∈ φ e, x u = (Y i).sum
  fail_if_success
    have _changed : _target := audit_stencil_adaptive
  let _target : Prop := ∀ (h k : ℕ) (x : ℕ → ℕ) (Y : ℕ → Multiset ℕ) (J : Finset ℕ)
    (c : ℕ → Fin h) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    0 < k → 2*k+1 ≤ J.card →
    5*k * ((J.powersetCard k) \ G).card * J.card +
    (∑ i ∈ J, offset Y c i) * (J.powersetCard k).card < J.card * (J.powersetCard k).card →
    Patch G k x (fun i => (Y i).sum) φ →
    ∃ i ∈ J, (Y i).card = h ∧ ∃ e ∈ G, ∃ u ∈ φ e, x u = (Y i).sum
  fail_if_success
    have _changed : _target := audit_stencil_adaptive
  let _target : Prop := ∀ (k : ℕ) (T : Finset (Finset ℕ)), True →
    ¬ infinite_test {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k T
  fail_if_success
    have _changed : _target := audit_stencil_square
  let _target : Prop := ∀ (k : ℕ) (T : Finset (Finset ℕ)), Detects k T →
    infinite_test {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k T
  fail_if_success
    have _changed : _target := audit_stencil_square
  let _target : Prop := ∀ (k : ℕ) (T : Finset (Finset ℕ)), Detects k T →
    ¬ infinite_test {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^3} 4 k T
  fail_if_success
    have _changed : _target := audit_stencil_square
  let _target : Prop := ∀ (k : ℕ) (T : Finset (Finset ℕ)), Detects k T →
    ¬ infinite_test {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 5 k T
  fail_if_success
    have _changed : _target := audit_stencil_square
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    True → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k → 2*k+1 ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) = ∑ i ∈ e, (Y i).sum) →
    (J \ B).card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_scale
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → Monotone d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k → 2*k+1 ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) = ∑ i ∈ e, (Y i).sum) →
    (J \ B).card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_scale
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k → 2*k ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) = ∑ i ∈ e, (Y i).sum) →
    (J \ B).card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_scale
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k → 2*k+1 ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ True ∧ (Y i).card ≤ 4) →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) = ∑ i ∈ e, (Y i).sum) →
    (J \ B).card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_scale
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k → 2*k+1 ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 5) →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) = ∑ i ∈ e, (Y i).sum) →
    (J \ B).card * (J.powersetCard k).card ≤ 5*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_scale
  let _target : Prop := ∀ (A : Set ℕ) (I J B : Finset ℕ) (k : ℕ) (d : ℕ → ℕ)
    (Y : ℕ → Multiset ℕ) (G : Finset (Finset ℕ)) (φ : Finset ℕ → Finset ℕ),
    Aligned A → StrictMono d → (∀ i ∈ I, 4^(d i) ∈ A) → 0 < k → 2*k+1 ≤ J.card →
    (∀ i ∈ J \ B, (∀ a ∈ Y i, a ∈ A) ∧ (Y i).Nodup ∧ (Y i).card ≤ 4) →
    (∀ e ∈ G, φ e ∈ I.powersetCard k) → Set.InjOn φ (G : Set (Finset ℕ)) →
    (∀ e ∈ G, (∑ i ∈ φ e, 3*4^(d i)) = ∑ i ∈ e, (Y i).sum) →
    (J \ B).card * (J.powersetCard k).card ≤ 4*k * ((J.powersetCard k) \ G).card * J.card
  fail_if_success
    have _changed : _target := audit_stencil_scale
  trivial

set_option maxHeartbeats 2400000 in
example : True := by
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (basisOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∃ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∀ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∃ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A → ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∃ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∀ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∃ F : Finset ℕ, ∃ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∃ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 6*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∃ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F false)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h < t) ∧
      ∃ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∃ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+1), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+2)*(2*(h+d+1)+1)+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ (d : ℕ) (A : Set ℕ), (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
      ∃ F : Finset ℕ, ∀ T ⊆ (Finset.range (2*(h+d+1)+1)).powersetCard (h+d+2), T.card ≤ 5*(h+d+1) →
        covers A h (h+d+1) ((2*h+1)*(2*(h+d+1)+1)+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_answer
  let _target : Prop := ∀ k : ℕ, 1 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h+1)*(2*k+1) ≤ q →
      (HasRestrictedOrder A h ↔ ∃ F, covers A h k q T F false) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k q T F true)
  fail_if_success
    have _changed : _target := audit_fixed_cover
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h+1)*(2*k+1) ≤ q →
      (HasRestrictedOrder A h ↔ ∃ F, covers A h k q T F false) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k q T F true)
  fail_if_success
    have _changed : _target := audit_fixed_cover
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∃ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h+1)*(2*k+1) ≤ q →
      (HasRestrictedOrder A h ↔ ∃ F, covers A h k q T F false) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k q T F true)
  fail_if_success
    have _changed : _target := audit_fixed_cover
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 4*k ∧
    ∀ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h+1)*(2*k+1) ≤ q →
      (HasRestrictedOrder A h ↔ ∃ F, covers A h k q T F false) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k q T F true)
  fail_if_success
    have _changed : _target := audit_fixed_cover
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h)*(2*k+1) ≤ q →
      (HasRestrictedOrder A h ↔ ∃ F, covers A h k q T F false) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k q T F true)
  fail_if_success
    have _changed : _target := audit_fixed_cover
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h+1)*(2*k+1) ≤ q →
      (HasRestrictedOrder A (h+1) ↔ ∃ F, covers A h k q T F false) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k q T F true)
  fail_if_success
    have _changed : _target := audit_fixed_cover
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h+1)*(2*k+1) ≤ q →
      (HasRestrictedOrder A h ↔ ∃ F, covers A h k q T F true) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k q T F true)
  fail_if_success
    have _changed : _target := audit_fixed_cover
  let _target : Prop := ∀ k : ℕ, 2 ≤ k →
    ∃ T ⊆ (Finset.range (2*k+1)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h q : ℕ, HasOrder A h → (2*h+1)*(2*k+1) ≤ q →
      (HasRestrictedOrder A h ↔ ∃ F, covers A h k q T F false) ∧
      ((∃ F, covers A h k q T F false) ↔ ∃ F, covers A h k (q+1) T F true)
  fail_if_success
    have _changed : _target := audit_fixed_cover
  let _target : Prop := (∀ m n : ℕ, 628 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
      squareTriple m ∨ squareTriple n) →
    ∀ A : Set ℕ, positiveTriangles ⊆ A → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 3 k (7*(2*k+1)+1) T (Finset.range 79) true
  fail_if_success
    have _changed : _target := audit_fixed_pair
  let _target : Prop := (∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 1 → m ≠ n →
      squareTriple m ∨ squareTriple n) →
    ∀ A : Set ℕ, positiveTriangles ⊆ A → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 3 k (7*(2*k+1)+1) T (Finset.range 79) true
  fail_if_success
    have _changed : _target := audit_fixed_pair
  let _target : Prop := (∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m = n →
      squareTriple m ∨ squareTriple n) →
    ∀ A : Set ℕ, positiveTriangles ⊆ A → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 3 k (7*(2*k+1)+1) T (Finset.range 79) true
  fail_if_success
    have _changed : _target := audit_fixed_pair
  let _target : Prop := (∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
      squareTriple m ∧ squareTriple n) →
    ∀ A : Set ℕ, positiveTriangles ⊆ A → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 3 k (7*(2*k+1)+1) T (Finset.range 79) true
  fail_if_success
    have _changed : _target := audit_fixed_pair
  let _target : Prop := (∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
      squareTriple m ∨ squareTriple n) →
    ∀ A : Set ℕ, A ⊆ positiveTriangles → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 3 k (7*(2*k+1)+1) T (Finset.range 79) true
  fail_if_success
    have _changed : _target := audit_fixed_pair
  let _target : Prop := (∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
      squareTriple m ∨ squareTriple n) →
    ∀ A : Set ℕ, positiveTriangles ⊆ A → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 2 k (7*(2*k+1)+1) T (Finset.range 79) true
  fail_if_success
    have _changed : _target := audit_fixed_pair
  let _target : Prop := (∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
      squareTriple m ∨ squareTriple n) →
    ∀ A : Set ℕ, positiveTriangles ⊆ A → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 3 k (6*(2*k+1)+1) T (Finset.range 79) true
  fail_if_success
    have _changed : _target := audit_fixed_pair
  let _target : Prop := (∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
      squareTriple m ∨ squareTriple n) →
    ∀ A : Set ℕ, positiveTriangles ⊆ A → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 3 k (7*(2*k+1)+1) T (Finset.range 78) true
  fail_if_success
    have _changed : _target := audit_fixed_pair
  let _target : Prop := (∀ m n : ℕ, 627 < m → 627 < n → m % 8 = 3 → n % 8 = 3 → m ≠ n →
      squareTriple m ∨ squareTriple n) →
    ∀ A : Set ℕ, positiveTriangles ⊆ A → ∀ k : ℕ, ∀ T ⊆ (Finset.range (2*k+1)).powersetCard k,
      covers A 3 k (7*(2*k+1)+1) T (Finset.range 79) false
  fail_if_success
    have _changed : _target := audit_fixed_pair
  let _target : Prop := True →
    basisOrder positiveTriangles = 3 ∧ restrictedOrder positiveTriangles = 3 ∧
      ∀ k : ℕ, fixedLaw positiveTriangles 3 k
  fail_if_success
    have _changed : _target := audit_fixed_triangles
  let _target : Prop := halterKochPair →
    basisOrder positiveTriangles = 4 ∧ restrictedOrder positiveTriangles = 3 ∧
      ∀ k : ℕ, fixedLaw positiveTriangles 3 k
  fail_if_success
    have _changed : _target := audit_fixed_triangles
  let _target : Prop := halterKochPair →
    basisOrder positiveTriangles = 3 ∧ restrictedOrder positiveTriangles = 2 ∧
      ∀ k : ℕ, fixedLaw positiveTriangles 3 k
  fail_if_success
    have _changed : _target := audit_fixed_triangles
  let _target : Prop := halterKochPair →
    basisOrder positiveTriangles = 3 ∧ restrictedOrder positiveTriangles = 3 ∧
      ∃ k : ℕ, fixedLaw positiveTriangles 3 k
  fail_if_success
    have _changed : _target := audit_fixed_triangles
  let _target : Prop := halterKochPair →
    basisOrder positiveTriangles = 3 ∧ restrictedOrder positiveTriangles = 3 ∧
      ∀ k : ℕ, fixedLaw positiveTriangles 4 k
  fail_if_success
    have _changed : _target := audit_fixed_triangles
  let _target : Prop := ∀ b : ℕ, ∀ A : Set ℕ, A ⊆ shifted b → Aligned A →
    HasOrder A 4 ∧ (∀ t, HasOrder A t → 4 ≤ t) ∧ ∀ k : ℕ, 0 < k → ¬ fixedLaw A 4 k
  fail_if_success
    have _changed : _target := audit_fixed_shifted
  let _target : Prop := ∀ b : ℕ, ∀ A : Set ℕ, shifted b ⊆ A → True →
    HasOrder A 4 ∧ (∀ t, HasOrder A t → 4 ≤ t) ∧ ∀ k : ℕ, 0 < k → ¬ fixedLaw A 4 k
  fail_if_success
    have _changed : _target := audit_fixed_shifted
  let _target : Prop := ∀ b : ℕ, ∀ A : Set ℕ, shifted b ⊆ A → Aligned A →
    HasOrder A 3 ∧ (∀ t, HasOrder A t → 4 ≤ t) ∧ ∀ k : ℕ, 0 < k → ¬ fixedLaw A 4 k
  fail_if_success
    have _changed : _target := audit_fixed_shifted
  let _target : Prop := ∀ b : ℕ, ∀ A : Set ℕ, shifted b ⊆ A → Aligned A →
    HasOrder A 4 ∧ (∀ t, HasOrder A t → 5 ≤ t) ∧ ∀ k : ℕ, 0 < k → ¬ fixedLaw A 4 k
  fail_if_success
    have _changed : _target := audit_fixed_shifted
  let _target : Prop := ∀ b : ℕ, ∀ A : Set ℕ, shifted b ⊆ A → Aligned A →
    HasOrder A 4 ∧ (∀ t, HasOrder A t → 4 ≤ t) ∧ ∀ k : ℕ, 0 ≤ k → ¬ fixedLaw A 4 k
  fail_if_success
    have _changed : _target := audit_fixed_shifted
  let _target : Prop := ∀ b : ℕ, ∀ A : Set ℕ, shifted b ⊆ A → Aligned A →
    HasOrder A 4 ∧ (∀ t, HasOrder A t → 4 ≤ t) ∧ ∀ k : ℕ, 0 < k → fixedLaw A 4 k
  fail_if_success
    have _changed : _target := audit_fixed_shifted
  let _target : Prop := ∀ b : ℕ, ∀ A : Set ℕ, shifted b ⊆ A → Aligned A →
    HasOrder A 4 ∧ (∀ t, HasOrder A t → 4 ≤ t) ∧ ∀ k : ℕ, 0 < k → ¬ fixedLaw A 5 k
  fail_if_success
    have _changed : _target := audit_fixed_shifted
  let _target : Prop := ∀ k : ℕ, 0 ≤ k → ¬ fixedLaw {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k
  fail_if_success
    have _changed : _target := audit_fixed_negative
  let _target : Prop := ∀ k : ℕ, 0 < k → fixedLaw {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 4 k
  fail_if_success
    have _changed : _target := audit_fixed_negative
  let _target : Prop := ∀ k : ℕ, 0 < k → ¬ fixedLaw {a : ℕ | ∃ n : ℕ, 0 ≤ n ∧ a = n^2} 4 k
  fail_if_success
    have _changed : _target := audit_fixed_negative
  let _target : Prop := ∀ k : ℕ, 0 < k → ¬ fixedLaw {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^3} 4 k
  fail_if_success
    have _changed : _target := audit_fixed_negative
  let _target : Prop := ∀ k : ℕ, 0 < k → ¬ fixedLaw {a : ℕ | ∃ n : ℕ, 0 < n ∧ a = n^2} 3 k
  fail_if_success
    have _changed : _target := audit_fixed_negative
  trivial

example : True := by
  let _target : Prop := ∀ A : Set ℕ, (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔
      ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧
        ∃ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x →
          (∀ i < m, Four.collision A h (x i)) → Four.triangle A h x m)
  fail_if_success
    have _changed : _target := audit_four_answer
  let _target : Prop := ∃ B : Set ℕ, HasOrder B 2 ∧ (∀ t, HasOrder B t → 2 ≤ t) ∧
    Four.threeTest B 2 ∧ ¬ Four.test B 2 ∧ restrictedOrder B = basisOrder B
  fail_if_success
    have _changed : _target := audit_no_three
  let _target : Prop := ∀ (A : Set ℕ) (h k : ℕ), HasOrder A h → 1 ≤ k →
    (HasRestrictedOrder A h ↔ Clique.criterion A h k)
  fail_if_success
    have _changed : _target := audit_clique_criterion
  trivial

example : True := by
  let _target : Prop := ∀ m : ℕ, Four.tetrahedron Shadow.squares 4 Four.tower m
  fail_if_success
    have _changed : _target := Four.no_four
  let _target : Prop := ∀ A : Set ℕ, positiveTriangles ⊆ A →
    ∀ x : ℕ → ℕ, StrictMono x → Four.tetrahedron A 3 x 84
  fail_if_success
    have _changed : _target := Four.triangles_84
  trivial

example : True := by
  let _target : Prop := ∀ (n : ℕ) (P : Finset (Fin n) → Prop) (F : Fin n → Set Rank.Tape),
    (∀ i, Rank.Fsigma (F i)) → ∃ x : Rank.Tape, HasOrder (Erdos338.toSet x) 2 ∧
      ¬ (restrictedOrder (Erdos338.toSet x) = basisOrder (Erdos338.toSet x) ↔ P (Rank.Diagonal.yes F x))
  fail_if_success
    have _changed : _target := audit_boolean_impossible
  let _target : Prop := ∀ (n : ℕ) (F : Fin n → Set Rank.Tape), ∀ b : Bool,
    ∃ x : Rank.Tape, (∃ h, HasOrder (Erdos338.toSet x) h) ∧
      ¬ (restrictedOrder (Erdos338.toSet x) = basisOrder (Erdos338.toSet x) ↔
        x ∈ (if b then (Rank.Diagonal.finiteDifference F)ᶜ else Rank.Diagonal.finiteDifference F))
  fail_if_success
    have _changed : _target := audit_both_parities
  let _target : Prop := ∀ n : ℕ,
    (∀ A, Rank.Diagonal.D n A → Rank.Diagonal.D n A ∧ Rank.Diagonal.D n Aᶜ) ∧
      ∃ B, Rank.Diagonal.D (n+1) B ∧ ¬ Rank.Diagonal.D n B ∧ ¬ Rank.Diagonal.D n Bᶜ
  fail_if_success
    have _changed : _target := audit_strict_successor
  let _target : Prop := Rank.DifferenceOmega Rank.equalOrder ∧ Rank.DifferenceOmega Rank.equalOrderᶜ ∧
    ∀ n : ℕ, ¬ Rank.Diagonal.D n Rank.equalOrder ∧ ¬ Rank.Diagonal.D n Rank.equalOrderᶜ
  fail_if_success
    have _changed : _target := audit_limit_polarity
  let _target : Prop := ∀ h : ℕ, 2 ≤ h →
    Rank.Diagonal.D (2*h-4) (Rank.boundedEqual h) ∧
    ¬ Rank.Diagonal.D (2*h-3) (Rank.boundedEqual h)ᶜ
  fail_if_success
    have _changed : _target := audit_sharp_budget
  let _target : Prop :=
    let A : Set ℕ := {n | 0<n ∧ ∀ j : ℕ, n ≤ 8^(j+1) ∨ 2*8^(j+1)<n}
    basisOrder A = 2 ∧ restrictedOrder A = 2 ∧
    (∀ i : ℕ, 2*8^(i+1) ∉ resSumset A 2) ∧
    (∀ x : ℕ → ℕ, StrictMono x → (∀ i < 6, 0<x i) → Four.triangle A 2 x 6) ∧
    Four.threeTest A 2 ∧ ¬ Four.test A 2
  fail_if_success
    have _changed : _target := audit_explicit_interval_basis
  let _target : Prop := ∀ A : Set ℕ, (∃ h, CrossRead338.HasOrder A h) →
    (CrossRead338.restrictedOrder A ≠ CrossRead338.basisOrder A ↔
      CrossRead338.erdos_338.variants.eq_order.answer A)
  fail_if_success
    have _changed : _target := audit_fc_graph
  trivial

#print axioms Erdos338.Binary.reduction
#print axioms Erdos338.Binary.finite_test
#print axioms Erdos338.Binary.finite_sharp
#print axioms Erdos338.Binary.box_bound
#print axioms Erdos338.Binary.square_one
#print axioms Erdos338.Binary.height
#print axioms Erdos338.Binary.coord
#print axioms Erdos338.Binary.samples_iff
#print axioms Erdos338.Binary.mem_initial
#print axioms Erdos338.Binary.read_box
#print axioms Erdos338.Binary.first_bound
#print axioms Erdos338.Binary.second_bound
#print axioms Erdos338.Binary.small_tests
#print axioms Erdos338.Binary.necessary
#print axioms Erdos338.Binary.recognize
#print axioms Erdos338.Binary.query_card
#print axioms Erdos338.Binary.prefix_representative
#print axioms Erdos338.Binary.queries
#print axioms Erdos338.Binary.eight_correct
#print axioms Erdos338.Binary.five_correct
#print axioms Erdos338.Binary.reduced_rep
#print axioms Erdos338.Binary.two_ne_three
#print axioms Erdos338.Binary.prefix_iff
#print axioms Erdos338.Binary.exceptional_orders
#print axioms Erdos338.Binary.primitive_one
#print axioms Erdos338.Binary.sharp_witnesses
#print axioms Erdos338.Binary.witness_orders
#print axioms Erdos338.Binary.shorter_agree
#print axioms Erdos338.Binary.smaller_tests
#print axioms Erdos338.Binary.no_shorter
#print axioms Erdos338.Binary.prefix_count
#print axioms Erdos338.Binary.prefix_universe
#print axioms Erdos338.Binary.no_four_rows
#print axioms Erdos338.Binary.no_four
#print axioms Erdos338.Binary.fixed_rows_lower
#print axioms Erdos338.Binary.fixed_lower
#print axioms Erdos338.Binary.fixed_minimum

example : True := by
  let _target : Prop :=
    Binary.Classification → ∀ {A : Set ℕ}, Binary.Family A →
      (basisOrder A ≠ restrictedOrder A ↔ Binary.initial A 10 ∈ Binary.rows)
  fail_if_success
    have _changed : _target := @Erdos338.Binary.prefix_iff
  let _target : Prop :=
    Binary.Classification → ∀ m : ℕ, m ≤ 11 →
      ¬ ∃ P : List ℕ → Prop, ∀ A : Set ℕ, Binary.Family A →
        (basisOrder A ≠ restrictedOrder A ↔ P (Binary.initial A m))
  fail_if_success
    have _changed : _target := @Erdos338.Binary.no_shorter
  let _target : Prop :=
    ∀ {a b c : ℤ}, Binary.Reduced a b c →
      (Binary.initial (Binary.values a b c) 11 ∈ Binary.rows ↔ (a,b,c) ∈ Binary.three)
  fail_if_success
    have _changed : _target := @Erdos338.Binary.recognize
  let _target : Prop :=
    Binary.Classification → ∀ {A : Set ℕ}, Binary.Family A →
      Binary.initial A 11 ∈ Binary.rows → basisOrder A = 2 ∧ restrictedOrder A = 2
  fail_if_success
    have _changed : _target := @Erdos338.Binary.exceptional_orders
  let _target : Prop :=
    Binary.Classification → ∀ {A : Set ℕ}, Binary.Family A →
      (basisOrder A ≠ restrictedOrder A ↔ Binary.Eight A) ∧
      (basisOrder A = restrictedOrder A ↔ Binary.Five A)
  fail_if_success
    have _changed : _target := @Erdos338.Binary.smaller_tests
  let _target : Prop :=
    ∀ {A : Set ℕ}, Binary.Family A →
      (basisOrder A ≠ restrictedOrder A ↔ Binary.initial A 11 ∈ Binary.rows)
  fail_if_success
    have _changed : _target := @Erdos338.Binary.prefix_iff
  let _target : Prop :=
    Binary.Classification → ∀ k : ℕ,
      (∃ q : List ℕ, q.length ≤ k ∧ (∀ i ∈ q, 1 ≤ i ∧ i ≤ 11) ∧
        ∃ P : List Bool → Prop, ∀ A : Set ℕ, Binary.Family A →
          (basisOrder A ≠ restrictedOrder A ↔ P (Binary.replies q A))) ↔ 7 ≤ k
  fail_if_success
    have _changed : _target := @Erdos338.Binary.fixed_minimum
  let _target : Prop :=
    Binary.allPrefixes.length = 147 ∧ Binary.allPrefixes.Nodup ∧
      (Binary.allPrefixes.filter Binary.rows.contains).length = 6
  fail_if_success
    have _changed : _target := @Erdos338.Binary.prefix_count
  trivial

#print axioms Erdos338.Binary.chart_four
#print axioms Erdos338.Binary.lower_four
#print axioms Erdos338.Binary.Sphere.power_idem
#print axioms Erdos338.Binary.Sphere.sign
#print axioms Erdos338.Binary.Sphere.common_radius
#print axioms Erdos338.Binary.Sphere.prepare
#print axioms Erdos338.Binary.Sphere.separate
#print axioms Erdos338.Binary.chart_exact_four
#print axioms Erdos338.Binary.exact_four
#print axioms Erdos338.Binary.orders_four
#print axioms Erdos338.Binary.classification_four
#print axioms Erdos338.Binary.classification_iff_remaining
#print axioms Erdos338.Binary.prefix_remaining

/- Check the exact shape of the new statements, including the absence of a classification argument, alongside nearby changes. -/
example : True := by
  let _target : Prop :=
    ∀ {a b c : ℤ}, Binary.Positive a b c → Binary.Primitive a b c →
      16 ∣ 4*a*c-b^2 →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) = (4,4)
  have _positive₁ : ∀ {a b c : ℤ}, Binary.Positive a b c → Binary.Primitive a b c →
      32 ∣ 4*a*c-b^2 →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) = (4,4) :=
    @Erdos338.Binary.orders_four
  have _positive₂ : ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      32 ∣ 4*a*c-b^2 →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        Binary.table a b c := @Erdos338.Binary.classification_four
  have _positive₃ : ∀ {a b c : ℤ}, Binary.Positive a b c → Binary.Primitive a b c →
      32 ∣ 4*a*c-b^2 → ∀ᶠ n : ℕ in atTop, ∃ B : Finset ℕ,
      (∀ z ∈ B, z ∈ Binary.values a b c) ∧ B.card = 4 ∧ ∑ z ∈ B, z = n :=
    @Erdos338.Binary.exact_four
  fail_if_success
    have _changed : _target := @Erdos338.Binary.orders_four
  let _target : Prop :=
    ∀ {a b c : ℤ}, Binary.Positive a b c → 32 ∣ 4*a*c-b^2 →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) = (4,4)
  fail_if_success
    have _changed : _target := @Erdos338.Binary.orders_four
  let _target : Prop :=
    ∀ {a b c : ℤ}, Binary.Positive a b c → Binary.Primitive a b c →
      32 ∣ 4*a*c-b^2 →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) = (4,5)
  fail_if_success
    have _changed : _target := @Erdos338.Binary.orders_four
  let _target : Prop :=
    ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) = Binary.table a b c
  fail_if_success
    have _changed : _target := @Erdos338.Binary.classification_four
  let _target : Prop :=
    ∀ {a b c : ℤ}, Binary.Positive a b c → Binary.Primitive a b c →
      32 ∣ 4*a*c-b^2 → ∀ᶠ n : ℕ in atTop, ∃ B : Finset ℕ,
      (∀ z ∈ B, z ∈ Binary.values a b c) ∧ B.card = 3 ∧ ∑ z ∈ B, z = n
  fail_if_success
    have _changed : _target := @Erdos338.Binary.exact_four
  let _target : Prop :=
    ∀ {V : Set ℕ}, Binary.Family V →
      (basisOrder V ≠ restrictedOrder V ↔ Binary.initial V 11 ∈ Binary.rows)
  fail_if_success
    have _changed : _target := @Erdos338.Binary.prefix_remaining
  trivial

#print axioms ThreeSquares.sum_three_sq_of_not
#print axioms Erdos338.Binary.universal101
#print axioms Erdos338.Binary.universal102
#print axioms Erdos338.Binary.orders101
#print axioms Erdos338.Binary.orders102
#print axioms Erdos338.Binary.Seven.universal
#print axioms Erdos338.Binary.Seven.orders112
#print axioms Erdos338.Binary.orders_two
#print axioms Erdos338.Binary.classification_two
#print axioms Erdos338.Binary.recognize_two
#print axioms Erdos338.Binary.testTwo_orders
#print axioms Erdos338.Binary.testFour_iff_disc
#print axioms Erdos338.Binary.testFour_iff_cutoff
#print axioms Erdos338.Binary.testFour_orders
#print axioms Erdos338.Binary.classification_iff_rowsWithThree
#print axioms Erdos338.Binary.odd_descent
#print axioms Erdos338.Binary.even_descent
#print axioms Erdos338.Binary.ten_candidates
#print axioms Erdos338.Binary.lower_three
#print axioms Erdos338.Binary.three_chart
#print axioms Erdos338.Binary.three_select_short
#print axioms Erdos338.Binary.three_odd
#print axioms Erdos338.Binary.Sphere.integral_spin
#print axioms Erdos338.Binary.Sphere.plane_lift
#print axioms Erdos338.Binary.exact_three
#print axioms Erdos338.Binary.upper_three
#print axioms Erdos338.Binary.classification_three
#print axioms Erdos338.Binary.classification_outside_seven
#print axioms Erdos338.Binary.classification_iff_seven
#print axioms Erdos338.Binary.lower_seven
#print axioms Erdos338.Binary.Eisen.round_small3
#print axioms Erdos338.Binary.Eisen.prime_rep
#print axioms Erdos338.Binary.Eisen.universal
#print axioms Erdos338.Binary.Eisen.universal103
#print axioms Erdos338.Binary.five_f_except
#print axioms Erdos338.Binary.five_g_except
#print axioms Erdos338.Binary.five_pair
#print axioms Erdos338.Binary.two_pair
#print axioms Erdos338.Binary.ten_pair
#print axioms Erdos338.Binary.seven_of_cover
#print axioms Erdos338.Binary.classification_outside_two
#print axioms Erdos338.Binary.even_ten
#print axioms Erdos338.Binary.classification_iff_odd
#print axioms Erdos338.Binary.Sphere.odd_primitive_four
#print axioms Erdos338.Binary.ten_A
#print axioms Erdos338.Binary.ten_B19
#print axioms Erdos338.Binary.ten_B
#print axioms Erdos338.Binary.odd_ten
#print axioms Erdos338.Binary.odd_covers
#print axioms Erdos338.Binary.classification
#print axioms Erdos338.Binary.orders_from_set
#print axioms Erdos338.Binary.prefix_unconditional
#print axioms Erdos338.Binary.equality_unconditional
#print axioms Erdos338.Binary.exceptional_unconditional
#print axioms Erdos338.Binary.sharp_orders
#print axioms Erdos338.Binary.sharp_prefix
#print axioms Erdos338.Binary.smaller_unconditional
#print axioms Erdos338.Binary.sharp_fixed
#print axioms Erdos338.Binary.sharp_adaptive

/- The theorem now proves the four rows. Check both the full table and its uses. -/
example : True := by
  let _target : Prop :=
    ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        if (a,b,c) ∈ Binary.seven then (3,3) else
        if (a,b,c) ∈ Binary.three then (2,2) else
        if 32 ∣ 4*a*c-b^2 then (4,4) else (3,3)
  have _positive : ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        if (a,b,c) ∈ Binary.seven then (2,3) else
        if (a,b,c) ∈ Binary.three then (2,2) else
        if 32 ∣ 4*a*c-b^2 then (4,4) else (3,3) :=
    @Erdos338.Binary.classification
  fail_if_success
    have _changed : _target := @Erdos338.Binary.classification
  trivial

example : True := by
  let _target : Prop :=
    ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        if (a,b,c) ∈ Binary.seven then (2,3) else
        if (a,b,c) ∈ Binary.three then (2,3) else
        if 32 ∣ 4*a*c-b^2 then (4,4) else (3,3)
  have _positive : ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        if (a,b,c) ∈ Binary.seven then (2,3) else
        if (a,b,c) ∈ Binary.three then (2,2) else
        if 32 ∣ 4*a*c-b^2 then (4,4) else (3,3) :=
    @Erdos338.Binary.classification
  fail_if_success
    have _changed : _target := @Erdos338.Binary.classification
  trivial

example : True := by
  let _target : Prop :=
    ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        if (a,b,c) ∈ Binary.seven then (2,3) else
        if (a,b,c) ∈ Binary.three then (2,2) else
        if 16 ∣ 4*a*c-b^2 then (4,4) else (3,3)
  have _positive : ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        if (a,b,c) ∈ Binary.seven then (2,3) else
        if (a,b,c) ∈ Binary.three then (2,2) else
        if 32 ∣ 4*a*c-b^2 then (4,4) else (3,3) :=
    @Erdos338.Binary.classification
  fail_if_success
    have _changed : _target := @Erdos338.Binary.classification
  trivial

example : True := by
  let _target : Prop :=
    ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        if (a,b,c) ∈ Binary.seven then (2,3) else
        if (a,b,c) ∈ Binary.three then (2,2) else
        if 32 ∣ 4*a*c-b^2 then (4,4) else (4,4)
  have _positive : ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        if (a,b,c) ∈ Binary.seven then (2,3) else
        if (a,b,c) ∈ Binary.three then (2,2) else
        if 32 ∣ 4*a*c-b^2 then (4,4) else (3,3) :=
    @Erdos338.Binary.classification
  fail_if_success
    have _changed : _target := @Erdos338.Binary.classification
  trivial

example : True := by
  let _target : Prop :=
    ∀ a b c : ℤ, Binary.Reduced a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        Binary.table a b c
  have _positive : ∀ a b c : ℤ, Binary.Reduced a b c → Binary.Primitive a b c →
      (basisOrder (Binary.values a b c), restrictedOrder (Binary.values a b c)) =
        Binary.table a b c :=
    @Erdos338.Binary.classification
  fail_if_success
    have _changed : _target := @Erdos338.Binary.classification
  trivial

example : True := by
  let _target : Prop :=
    ∀ {a b c : ℤ}, Binary.Positive a b c → Binary.Primitive a b c →
      ¬32 ∣ 4*a*c-b^2 → ∀ᶠ n : ℕ in atTop, ∃ F : Finset ℕ,
      (∀ z ∈ F, z ∈ Binary.values a b c) ∧ F.card = 2 ∧ ∑ z ∈ F, z = n
  have _positive : ∀ {a b c : ℤ}, Binary.Positive a b c → Binary.Primitive a b c →
      ¬32 ∣ 4*a*c-b^2 → ∀ᶠ n : ℕ in atTop, ∃ F : Finset ℕ,
      (∀ z ∈ F, z ∈ Binary.values a b c) ∧ F.card = 3 ∧ ∑ z ∈ F, z = n :=
    @Erdos338.Binary.exact_three
  fail_if_success
    have _changed : _target := @Erdos338.Binary.exact_three
  trivial

example : True := by
  let _target : Prop :=
    ∀ {a b c : ℤ}, (a,b,c) ∈ Binary.seven → 3 ≤ basisOrder (Binary.values a b c)
  have _positive : ∀ {a b c : ℤ}, (a,b,c) ∈ Binary.seven → 3 ≤ restrictedOrder (Binary.values a b c) :=
    @Erdos338.Binary.lower_seven
  fail_if_success
    have _changed : _target := @Erdos338.Binary.lower_seven
  trivial

example : True := by
  let _target : Prop :=
    ∀ {V : Set ℕ}, Binary.Family V →
      1 ∈ V → 3 ∈ V → (basisOrder V, restrictedOrder V) = (2,2)
  have _positive : ∀ {V : Set ℕ}, Binary.Family V →
      1 ∈ V → 2 ∈ V → (basisOrder V, restrictedOrder V) = (2,2) :=
    @Erdos338.Binary.testTwo_orders
  fail_if_success
    have _changed : _target := @Erdos338.Binary.testTwo_orders
  trivial

example : True := by
  let _target : Prop :=
    ∀ {V : Set ℕ}, Binary.Family V →
      Binary.TestFour V → (basisOrder V, restrictedOrder V) = (3,4)
  have _positive : ∀ {V : Set ℕ}, Binary.Family V →
      Binary.TestFour V → (basisOrder V, restrictedOrder V) = (4,4) :=
    @Erdos338.Binary.testFour_orders
  fail_if_success
    have _changed : _target := @Erdos338.Binary.testFour_orders
  trivial

example : True := by
  let _target : Prop :=
    ∀ n : ℕ, 42 < n → Odd n → Binary.RepresentsTwo 1 0 10 n ∧ Binary.RepresentsTwo 2 0 5 n
  have _positive : ∀ n : ℕ, 43 < n → Odd n → Binary.RepresentsTwo 1 0 10 n ∧ Binary.RepresentsTwo 2 0 5 n :=
    @Erdos338.Binary.odd_ten
  fail_if_success
    have _changed : _target := @Erdos338.Binary.odd_ten
  trivial

example : True := by
  let _target : Prop :=
    ∀ n : ℕ, 43 < n → Odd n → Binary.RepresentsTwo 1 0 10 n ∧ Binary.RepresentsTwo 2 0 7 n
  have _positive : ∀ n : ℕ, 43 < n → Odd n → Binary.RepresentsTwo 1 0 10 n ∧ Binary.RepresentsTwo 2 0 5 n :=
    @Erdos338.Binary.odd_ten
  fail_if_success
    have _changed : _target := @Erdos338.Binary.odd_ten
  trivial

example : True := by
  let _target : Prop :=
    ∀ {V : Set ℕ}, Binary.Family V →
      (basisOrder V ≠ restrictedOrder V ↔ Binary.initial V 10 ∈ Binary.rows)
  have _positive : ∀ {V : Set ℕ}, Binary.Family V →
      (basisOrder V ≠ restrictedOrder V ↔ Binary.initial V 11 ∈ Binary.rows) :=
    @Erdos338.Binary.prefix_unconditional
  fail_if_success
    have _changed : _target := @Erdos338.Binary.prefix_unconditional
  trivial

example : True := by
  let _target : Prop :=
    ∀ {V : Set ℕ}, Binary.Family V →
      (basisOrder V = restrictedOrder V ↔ Binary.initial V 11 ∈ Binary.rows)
  have _positive : ∀ {V : Set ℕ}, Binary.Family V →
      (basisOrder V = restrictedOrder V ↔ Binary.initial V 11 ∉ Binary.rows) :=
    @Erdos338.Binary.equality_unconditional
  fail_if_success
    have _changed : _target := @Erdos338.Binary.equality_unconditional
  trivial

example : True := by
  let _target : Prop :=
    ∀ {V : Set ℕ},
      (basisOrder V ≠ restrictedOrder V ↔ Binary.initial V 11 ∈ Binary.rows)
  have _positive : ∀ {V : Set ℕ}, Binary.Family V →
      (basisOrder V ≠ restrictedOrder V ↔ Binary.initial V 11 ∈ Binary.rows) :=
    @Erdos338.Binary.prefix_unconditional
  fail_if_success
    have _changed : _target := @Erdos338.Binary.prefix_unconditional
  trivial

example : True := by
  let _target : Prop :=
    ∀ {V : Set ℕ}, Binary.Family V →
      Binary.initial V 11 ∈ Binary.rows → basisOrder V = 2 ∧ restrictedOrder V = 2
  have _positive : ∀ {V : Set ℕ}, Binary.Family V →
      Binary.initial V 11 ∈ Binary.rows → basisOrder V = 2 ∧ restrictedOrder V = 3 :=
    @Erdos338.Binary.exceptional_unconditional
  fail_if_success
    have _changed : _target := @Erdos338.Binary.exceptional_unconditional
  trivial

example : True := by
  let _target : Prop :=
    ∀ m : ℕ, m < 12 → ¬ ∃ P : List ℕ → Prop, ∀ V : Set ℕ, Binary.Family V →
      (basisOrder V ≠ restrictedOrder V ↔ P (Binary.initial V m))
  have _positive : ∀ m : ℕ, m < 11 → ¬ ∃ P : List ℕ → Prop, ∀ V : Set ℕ, Binary.Family V →
      (basisOrder V ≠ restrictedOrder V ↔ P (Binary.initial V m)) :=
    @Erdos338.Binary.sharp_prefix
  fail_if_success
    have _changed : _target := @Erdos338.Binary.sharp_prefix
  trivial

example : True := by
  let _target : Prop :=
    ∀ {V : Set ℕ}, Binary.Family V →
      (basisOrder V ≠ restrictedOrder V ↔ Binary.Eight V) ∧
      (basisOrder V ≠ restrictedOrder V ↔ ¬Binary.Five V)
  have _positive : ∀ {V : Set ℕ}, Binary.Family V →
      (basisOrder V ≠ restrictedOrder V ↔ Binary.Eight V) ∧
      (basisOrder V ≠ restrictedOrder V ↔ Binary.Five V) :=
    @Erdos338.Binary.smaller_unconditional
  fail_if_success
    have _changed : _target := @Erdos338.Binary.smaller_unconditional
  trivial

example : True := by
  let _target : Prop :=
    ∀ k : ℕ, (∃ q : List ℕ, q.length ≤ k ∧ (∀ i ∈ q, 1 ≤ i ∧ i ≤ 11) ∧
      ∃ P : List Bool → Prop, ∀ V : Set ℕ, Binary.Family V →
        (basisOrder V ≠ restrictedOrder V ↔ P (Binary.replies q V))) ↔ 7 ≤ k
  have _positive : ∀ k : ℕ, (∃ q : List ℕ, q.length ≤ k ∧ (∀ i ∈ q, 1 ≤ i ∧ i ≤ 11) ∧
      ∃ P : List Bool → Prop, ∀ V : Set ℕ, Binary.Family V →
        (basisOrder V ≠ restrictedOrder V ↔ P (Binary.replies q V))) ↔ 8 ≤ k :=
    @Erdos338.Binary.sharp_fixed
  fail_if_success
    have _changed : _target := @Erdos338.Binary.sharp_fixed
  trivial

#print axioms Erdos338.Four.Shell.Band.clique
#print axioms Erdos338.Four.Shell.Band.passes
#print axioms Erdos338.Four.Shell.Data.band
#print axioms Erdos338.Four.Shell.Data.clique
#print axioms Erdos338.Four.Shell.Data.passes
#print axioms Erdos338.Four.Shell.Data.orders
#print axioms Erdos338.Four.Shell.orderThree
#print axioms Erdos338.Four.Shell.gapThree
#print axioms Erdos338.Four.Shell.Example.marked_iff
#print axioms Erdos338.Four.Shell.Example.same_marks
#print axioms Erdos338.Four.Shell.Example.data
#print axioms Erdos338.Four.Shell.Example.ordinary
#print axioms Erdos338.Four.Shell.Example.uniform
#print axioms Erdos338.Four.Shell.Example.pattern
#print axioms Erdos338.Four.Shell.Example.distinct
#print axioms Erdos338.Four.Shell.Example.arbitrary

example {A : Set ℕ} {h q d L M k : ℕ} (a : Four.Shell.Data A h q d L M k) (x : ℕ → ℕ) (inc : StrictMono x) : True := by
  let _target : Prop := Four.tetrahedron A h x (L + d + 2*q + 8*k + 7)
  have _positive : Four.tetrahedron A h x (L + d + 2*q + 8*k + 8) :=
    Four.Shell.Data.clique a inc
  fail_if_success
    have _changed : _target := Four.Shell.Data.clique a inc
  trivial

example {A : Set ℕ} {h q d L M k : ℕ} (a : Four.Shell.Data A h q d L M k) (o : HasOrder A h) (le : ∀ t, HasOrder A t → h ≤ t) : True := by
  let _target : Prop := restrictedOrder A ≠ basisOrder A
  have _positive : restrictedOrder A = basisOrder A :=
    Four.Shell.Data.orders a o le
  fail_if_success
    have _changed : _target := Four.Shell.Data.orders a o le
  trivial

example (t : ℕ) (D : ℕ → Prop) (x : ℕ → ℕ) (inc : StrictMono x) : True := by
  let _target : Prop := Four.tetrahedron (Four.Shell.Example.base t D) 3 x 59
  have _positive : Four.tetrahedron (Four.Shell.Example.base t D) 3 x 60 :=
    (Four.Shell.Example.uniform t D).1 x inc
  fail_if_success
    have _changed : _target := (Four.Shell.Example.uniform t D).1 x inc
  trivial

example (t i : ℕ) (D : ℕ → Prop) (it : i < t) : True := by
  let _target : Prop := Four.Shell.Example.site t i + 17 ∈ resSumset (Four.Shell.Example.base t D) 3 ↔ D i
  have _positive : Four.Shell.Example.site t i + 17 ∉ resSumset (Four.Shell.Example.base t D) 3 ↔ D i :=
    (Four.Shell.Example.pattern D it).2
  fail_if_success
    have _changed : _target := (Four.Shell.Example.pattern D it).2
  trivial

#print axioms Erdos338.Four.Pair.uniquePair
#print axioms Erdos338.Four.Pair.noAP
#print axioms Erdos338.Four.Pair.align
#print axioms Erdos338.Four.Pair.Game.step
#print axioms Erdos338.Four.Pair.Game.clique
#print axioms Erdos338.Four.Pair.Game.passes
#print axioms Erdos338.Four.Pair.rows
#print axioms Erdos338.Four.Pair.primary
#print axioms Erdos338.Four.Pair.wordRow
#print axioms Erdos338.Four.Pair.certificate
#print axioms Erdos338.Four.Pair.force
#print axioms Erdos338.Four.Pair.ordinary
#print axioms Erdos338.Four.Pair.coverage
#print axioms Erdos338.Four.Pair.obstruction
#print axioms Erdos338.Four.Pair.leastThree
#print axioms Erdos338.Four.Pair.inverse
#print axioms Erdos338.Four.Pair.decision
#print axioms Erdos338.Four.Pair.readBack
#print axioms Erdos338.Four.Pair.fromSet_iff
#print axioms Erdos338.Four.Pair.orderValue
#print axioms Erdos338.Four.Pair.fourTerms
#print axioms Erdos338.Four.Pair.exactOrders
#print axioms Erdos338.Four.Pair.powers_low
#print axioms Erdos338.Four.Pair.powers_unbounded
#print axioms Erdos338.Four.Pair.privatePowers_low
#print axioms Erdos338.Four.Pair.privatePowers_unbounded
#print axioms Erdos338.Four.Pair.powers_b4
#print axioms Erdos338.Four.Pair.privatePowers_injective
#print axioms Erdos338.Four.Pair.privatePowers_b4
#print axioms Erdos338.Four.Pair.readChannel
#print axioms Erdos338.Four.Pair.basis_injective
#print axioms Erdos338.Four.Pair.stopByPairs
#print axioms Erdos338.Four.Pair.blockStop
#print axioms Erdos338.Four.Pair.plusStop
#print axioms Erdos338.Four.Pair.shiftedStop
#print axioms Erdos338.Four.Pair.minusRun
#print axioms Erdos338.Four.Pair.positiveExamples
#print axioms Erdos338.Four.Pair.negativeExamples
#print axioms Erdos338.Four.Pair.maskedStop
#print axioms Erdos338.Four.Pair.maskedExamples
#print axioms Erdos338.Four.Pair.both
#print axioms Erdos338.Four.Pair.Noise.word_iff
#print axioms Erdos338.Four.Pair.Noise.vertices
#print axioms Erdos338.Four.Pair.Noise.shadow_iff
#print axioms Erdos338.Four.Pair.Noise.powers_spaced
#print axioms Erdos338.Four.Pair.Noise.bothColors
#print axioms Erdos338.Four.Pair.Noise.allVertices
#print axioms Erdos338.Four.Pair.Noise.translates
#print axioms Erdos338.Four.Pair.Noise.repeatedDifference
#print axioms Erdos338.Four.Pair.Noise.unlinked
#print axioms Erdos338.Four.Pair.Noise.noRunFour
#print axioms Erdos338.Four.Pair.blockP_b4
#print axioms Erdos338.Four.Pair.blockP_low
#print axioms Erdos338.Four.Pair.blockP_unbounded
#print axioms Erdos338.Four.Pair.independentFailures
#print axioms Erdos338.Four.Pair.noBound
#print axioms Erdos338.Four.Pair.Noise.exactVertices
#print axioms Erdos338.Four.Pair.Noise.constantEmpty
#print axioms Erdos338.Four.Pair.Noise.constantStop
#print axioms Erdos338.Four.Pair.Noise.phaseRun
#print axioms Erdos338.Four.Pair.Noise.contrast
#print axioms Erdos338.Four.Pair.Param.separate
#print axioms Erdos338.Four.Pair.Param.positive
#print axioms Erdos338.Four.Pair.Param.negative
#print axioms Erdos338.Four.Pair.Param.decision
#print axioms Erdos338.Four.Pair.Param.fortyOne
#print axioms Erdos338.Four.Pair.Param.orders
#print axioms Erdos338.Four.Pair.Color.positive
#print axioms Erdos338.Four.Pair.Color.fiftySeven
#print axioms Erdos338.Four.Pair.Color.oldShadow
#print axioms Erdos338.Four.Pair.Color.negative
#print axioms Erdos338.Four.Pair.Color.decision
#print axioms Erdos338.Four.Pair.Color.orders
#print axioms Erdos338.Four.Pair.Color.noiseShadow
#print axioms Erdos338.Four.Pair.Color.unlinked
#print axioms Erdos338.Four.Pair.Param.probe
#print axioms Erdos338.Four.Pair.Param.firstTwo
#print axioms Erdos338.Four.Pair.Param.candidates
#print axioms Erdos338.Four.Pair.Param.sumIfSecond
#print axioms Erdos338.Four.Pair.Param.terminates
#print axioms Erdos338.Four.Pair.Param.recover
#print axioms Erdos338.Four.Pair.Param.hidden

example {P Q E W : ℕ → Prop} (hp : Four.Pair.B4 P) {k : ℕ} (hk : 0 < k) (s : ¬ Four.Pair.Run (Four.Pair.shadow P Q E W) k) (x : ℕ → ℕ) (inc : StrictMono x) : True := by
  let _target : Prop := Four.tetrahedron (Four.Pair.basis P Q E W) 3 x (8*k+8)
  have _positive : Four.tetrahedron (Four.Pair.basis P Q E W) 3 x (8*k+9) :=
    Four.Pair.force hp hk s inc
  fail_if_success
    have _changed : _target := Four.Pair.force hp hk s inc
  trivial

example {P Q E W : ℕ → Prop} (hp : Four.Pair.B4 P) {k : ℕ} (hk : 0 < k) (s : ¬ Four.Pair.Run (Four.Pair.shadow P Q E W) k) : True := by
  let _target : Prop := HasRestrictedOrder (Four.Pair.basis P Q E W) 2
  have _positive : HasRestrictedOrder (Four.Pair.basis P Q E W) 3 :=
    Four.Pair.coverage hp hk s
  fail_if_success
    have _changed : _target := Four.Pair.coverage hp hk s
  trivial

example {P Q E W : ℕ → Prop} (hp : Four.Pair.B4 P) (hq : Four.Pair.B4 Q) (p0 : ¬ P 0) (q0 : ¬ Q 0) : True := by
  let _target : Prop := restrictedOrder (Four.Pair.basis P Q E W) ≠ basisOrder (Four.Pair.basis P Q E W) ↔ Four.Pair.fromSet (Four.Pair.basis P Q E W)
  have _positive : restrictedOrder (Four.Pair.basis P Q E W) = basisOrder (Four.Pair.basis P Q E W) ↔ Four.Pair.fromSet (Four.Pair.basis P Q E W) :=
    Four.Pair.fromSet_iff hp hq p0 q0
  fail_if_success
    have _changed : _target := Four.Pair.fromSet_iff hp hq p0 q0
  trivial

example {P Q E W : ℕ → Prop} (hp : Four.Pair.B4 P) (hq : Four.Pair.B4 Q) (p0 : ¬ P 0) (q0 : ¬ Q 0) : True := by
  let _target : Prop := restrictedOrder (Four.Pair.basis P Q E W) = 4 ↔ Four.Pair.fromSet (Four.Pair.basis P Q E W)
  have _positive : restrictedOrder (Four.Pair.basis P Q E W) = 3 ↔ Four.Pair.fromSet (Four.Pair.basis P Q E W) :=
    (Four.Pair.exactOrders hp hq p0 q0).2.1
  fail_if_success
    have _changed : _target := (Four.Pair.exactOrders hp hq p0 q0).2.1
  trivial

example {P Q E W : ℕ → Prop} (hp : Four.Pair.B4 P) (hq : Four.Pair.B4 Q) (p0 : ¬ P 0) (q0 : ¬ Q 0) : True := by
  let _target : Prop := restrictedOrder (Four.Pair.basis P Q E W) = 3 ↔ ¬ Four.Pair.fromSet (Four.Pair.basis P Q E W)
  have _positive : restrictedOrder (Four.Pair.basis P Q E W) = 4 ↔ ¬ Four.Pair.fromSet (Four.Pair.basis P Q E W) :=
    (Four.Pair.exactOrders hp hq p0 q0).2.2
  fail_if_success
    have _changed : _target := (Four.Pair.exactOrders hp hq p0 q0).2.2
  trivial

example (P Q E W : ℕ → Prop) : True := by
  let _target : Prop := basisOrder (Four.Pair.basis P Q E W) = 2
  have _positive : basisOrder (Four.Pair.basis P Q E W) = 3 :=
    Four.Pair.orderValue P Q E W
  fail_if_success
    have _changed : _target := Four.Pair.orderValue P Q E W
  trivial

example {P Q E W : ℕ → Prop} (hp : Four.Pair.B4 P) (hq : Four.Pair.B4 Q) (n : ℕ) (run : Four.Pair.Run (Four.Pair.shadow P Q E W) (n+4)) : True := by
  let _target : Prop := ∃ y, n ≤ y ∧ y ∈ resSumset (Four.Pair.basis P Q E W) 3
  have _positive : ∃ y, n ≤ y ∧ y ∉ resSumset (Four.Pair.basis P Q E W) 3 :=
    Four.Pair.inverse hp hq n run
  fail_if_success
    have _changed : _target := Four.Pair.inverse hp hq n run
  trivial

example {a : ℕ} (ha : 2 ≤ a) : True := by
  let _target : Prop := restrictedOrder (Four.Pair.member (Four.Pair.Param.gate a)) = 3 ↔ ∃ m : ℕ, a = 2^m
  have _positive : restrictedOrder (Four.Pair.member (Four.Pair.Param.gate a)) = 4 ↔ ∃ m : ℕ, a = 2^m :=
    (Four.Pair.Param.orders ha).2.2
  fail_if_success
    have _changed : _target := (Four.Pair.Param.orders ha).2.2
  trivial

example {a x y : ℕ} (ha : 2 ≤ a) (h : Four.Pair.Param.scan (Four.Pair.member (Four.Pair.Param.gate a)) x y) : True := by
  let _target : Prop := Four.Pair.Param.pick (Four.Pair.member (Four.Pair.Param.gate a)) x y ≠ a
  have _positive : Four.Pair.Param.pick (Four.Pair.member (Four.Pair.Param.gate a)) x y = a :=
    Four.Pair.Param.recover ha h
  fail_if_success
    have _changed : _target := Four.Pair.Param.recover ha h
  trivial

example {a : ℕ} (ha : 2 ≤ a) (c : ℕ → Bool) : True := by
  let _target : Prop := restrictedOrder (Four.Pair.Color.member a c) = 3 ↔ ∃ m : ℕ, a = 2^m
  have _positive : restrictedOrder (Four.Pair.Color.member a c) = 4 ↔ ∃ m : ℕ, a = 2^m :=
    (Four.Pair.Color.orders ha c).2.2
  fail_if_success
    have _changed : _target := (Four.Pair.Color.orders ha c).2.2
  trivial

#print axioms Erdos338.Four.Pair.Shift.pp_even
#print axioms Erdos338.Four.Pair.Shift.pp_large
#print axioms Erdos338.Four.Pair.Shift.pp_strict
#print axioms Erdos338.Four.Pair.Shift.pp_cross
#print axioms Erdos338.Four.Pair.Shift.pp_close
#print axioms Erdos338.Four.Pair.Shift.shift_small
#print axioms Erdos338.Four.Pair.Shift.pp_b4
#print axioms Erdos338.Four.Pair.Shift.shifted_eq
#print axioms Erdos338.Four.Pair.Shift.fill_pair
#print axioms Erdos338.Four.Pair.Shift.fill_nonzero
#print axioms Erdos338.Four.Pair.Shift.fill_avoids
#print axioms Erdos338.Four.Pair.Shift.fill_small
#print axioms Erdos338.Four.Pair.Shift.fill_zero
#print axioms Erdos338.Four.Pair.Shift.pp_mod
#print axioms Erdos338.Four.Pair.Shift.offs_mod
#print axioms Erdos338.Four.Pair.Shift.Plus.bound
#print axioms Erdos338.Four.Pair.Shift.Minus.bound
#print axioms Erdos338.Four.Pair.Shift.Up.mod
#print axioms Erdos338.Four.Pair.Shift.Down.mod
#print axioms Erdos338.Four.Pair.Shift.core_pos
#print axioms Erdos338.Four.Pair.Shift.minimal
#print axioms Erdos338.Four.Pair.Shift.core_away
#print axioms Erdos338.Four.Pair.Shift.locate_cell
#print axioms Erdos338.Four.Pair.Shift.matched
#print axioms Erdos338.Four.Pair.Shift.Touch.symm
#print axioms Erdos338.Four.Pair.Shift.filtered
#print axioms Erdos338.Four.Pair.Shift.realised
#print axioms Erdos338.Four.Pair.Shift.exact_edge
#print axioms Erdos338.Four.Pair.Shift.hub_minimal
#print axioms Erdos338.Four.Pair.Shift.hub_empty
#print axioms Erdos338.Four.Pair.Shift.asLayout
#print axioms Erdos338.Four.Pair.Shift.hub_edge
#print axioms Erdos338.Four.Pair.Shift.threeAway
#print axioms Erdos338.Four.Pair.Shift.transfer
#print axioms Erdos338.Four.Pair.Shift.reflect
#print axioms Erdos338.Four.Pair.Shift.lift_vertex
#print axioms Erdos338.Four.Pair.Shift.lift_tetrahedron
#print axioms Erdos338.Four.Pair.Shift.ask
#print axioms Erdos338.Four.Pair.Shift.play
#print axioms Erdos338.Four.Pair.Shift.force
#print axioms Erdos338.Four.Pair.Shift.source_pos
#print axioms Erdos338.Four.Pair.Shift.columns
#print axioms Erdos338.Four.Pair.Shift.three
#print axioms Erdos338.Four.Pair.Shift.four
#print axioms Erdos338.Four.Pair.Shift.extension
#print axioms Erdos338.Four.Pair.Shift.extension_touch
#print axioms Erdos338.Four.Pair.Shift.row_failure
#print axioms Erdos338.Four.Pair.Shift.failures
#print axioms Erdos338.Four.Pair.Shift.repeated_line
#print axioms Erdos338.Four.Pair.Shift.same_prefix
#print axioms Erdos338.Four.Pair.Shift.masks
#print axioms Erdos338.Four.Pair.Shift.Ambiguity.extension
#print axioms Erdos338.Four.Pair.Shift.Ambiguity.necessary
#print axioms Erdos338.Four.Pair.Shift.Ambiguity.row_failure
#print axioms Erdos338.Four.Pair.Shift.Ambiguity.two_cells
#print axioms Erdos338.Four.Pair.Shift.Ambiguity.same_prefix
#print axioms Erdos338.Four.Pair.Shift.Ambiguity.failures
#print axioms Erdos338.Four.Pair.Shift.Ambiguity.masks
#print axioms Erdos338.Four.Pair.Shift.read_rate
#print axioms Erdos338.Four.Pair.Shift.local_game
#print axioms Erdos338.Four.Pair.Shift.game
#print axioms Erdos338.Four.Pair.Shift.positive
#print axioms Erdos338.Four.Pair.Shift.sparse
#print axioms Erdos338.Four.Pair.Shift.negative
#print axioms Erdos338.Four.Pair.Shift.decision
#print axioms Erdos338.Four.Pair.Shift.comb_gap
#print axioms Erdos338.Four.Pair.Shift.comb_clear
#print axioms Erdos338.Four.Pair.Shift.comb_even
#print axioms Erdos338.Four.Pair.Shift.even_transport
#print axioms Erdos338.Four.Pair.Shift.periodic_bad
#print axioms Erdos338.Four.Pair.Shift.periodic
#print axioms Erdos338.Four.Pair.Shift.start_iff
#print axioms Erdos338.Four.Pair.Shift.read_probe
#print axioms Erdos338.Four.Pair.Shift.finite_decision
#print axioms Erdos338.Four.Pair.Shift.both
#print axioms Erdos338.Four.Pair.Shift.Eight.strict
#print axioms Erdos338.Four.Pair.Shift.Eight.growth
#print axioms Erdos338.Four.Pair.Shift.Eight.least
#print axioms Erdos338.Four.Pair.Shift.Eight.exclude
#print axioms Erdos338.Four.Pair.Shift.Sharp.collisions
#print axioms Erdos338.Four.Pair.Shift.Sharp.missing
#print axioms Erdos338.Four.Pair.Shift.Sharp.exclude
#print axioms Erdos338.Four.Pair.Shift.Sharp.exclude_le
#print axioms Erdos338.Four.Pair.Shift.Sharp.admissible
#print axioms Erdos338.Four.Pair.Shift.sharp
#print axioms Erdos338.Four.bandsStrict
#print axioms Erdos338.Four.bands
#print axioms Erdos338.Four.Pair.Shift.Strategy.gap
#print axioms Erdos338.Four.Pair.Shift.Strategy.strict
#print axioms Erdos338.Four.Pair.Shift.Strategy.collisions
#print axioms Erdos338.Four.Pair.Shift.Strategy.observations
#print axioms Erdos338.Four.Pair.Shift.Strategy.win
#print axioms Erdos338.Four.Pair.Shift.Strategy.disable
#print axioms Erdos338.Four.Pair.Shift.Strategy.refute
#print axioms Erdos338.Four.Pair.Shift.Strategy.no_common
#print axioms Erdos338.Four.Pair.Shift.Strategy.separation
#print axioms Erdos338.Four.Pair.Shift.Strategy.first
#print axioms Erdos338.Four.Pair.Shift.delayed_prefix
#print axioms Erdos338.Four.Pair.Shift.delayed_neighbours
#print axioms Erdos338.Four.Pair.Shift.decoy_at
#print axioms Erdos338.Four.Pair.Shift.decoy
#print axioms Erdos338.Four.Pair.Shift.beyond
#print axioms Erdos338.Four.Pair.Shift.other_order
#print axioms Erdos338.Four.Pair.Shift.four_bits
#print axioms Erdos338.Four.Pair.Shift.FourBits.label
#print axioms Erdos338.Four.Pair.Shift.FourBits.recover_all
#print axioms Erdos338.Four.Pair.Shift.FourBits.change_one
#print axioms Erdos338.Four.Pair.Shift.FourBits.necessary
#print axioms Erdos338.Four.Pair.Shift.FourBits.lower
#print axioms Erdos338.Four.Pair.Shift.transcript
#print axioms Erdos338.Four.Pair.Shift.not_three
#print axioms Erdos338.Four.Pair.Shift.optimal

example {g : Four.Pair.Shift.Network} {N b : ℕ} {Z Q : ℕ → Prop} (hq : Four.Pair.Shift.Layout g N b Z Q) (hc : Four.Pair.Shift.Clear g) : True := by
  let _target : Prop := basisOrder (Four.Pair.Shift.family N Q) = 2
  have _positive : basisOrder (Four.Pair.Shift.family N Q) = 3 :=
    (Four.Pair.Shift.decision hq hc).1
  fail_if_success
    have _changed : _target := (Four.Pair.Shift.decision hq hc).1
  trivial

example {g : Four.Pair.Shift.Network} {N b : ℕ} {Z Q : ℕ → Prop} (hq : Four.Pair.Shift.Layout g N b Z Q) (hc : Four.Pair.Shift.Clear g) : True := by
  let _target : Prop := restrictedOrder (Four.Pair.Shift.family N Q) ≠ basisOrder (Four.Pair.Shift.family N Q) ↔ ∃ r, Four.Pair.Shift.rate (Four.Pair.Shift.family N Q) r
  have _positive : restrictedOrder (Four.Pair.Shift.family N Q) = basisOrder (Four.Pair.Shift.family N Q) ↔ ∃ r, Four.Pair.Shift.rate (Four.Pair.Shift.family N Q) r :=
    (Four.Pair.Shift.decision hq hc).2.1
  fail_if_success
    have _changed : _target := (Four.Pair.Shift.decision hq hc).2.1
  trivial

example {g : Four.Pair.Shift.Network} {N b : ℕ} {Z Q : ℕ → Prop} (hq : Four.Pair.Shift.Layout g N b Z Q) (hc : Four.Pair.Shift.Clear g) : True := by
  let _target : Prop := restrictedOrder (Four.Pair.Shift.family N Q) = 4 ↔ ∃ r, Four.Pair.Shift.rate (Four.Pair.Shift.family N Q) r
  have _positive : restrictedOrder (Four.Pair.Shift.family N Q) = 4 ↔ ¬∃ r, Four.Pair.Shift.rate (Four.Pair.Shift.family N Q) r :=
    (Four.Pair.Shift.decision hq hc).2.2
  fail_if_success
    have _changed : _target := (Four.Pair.Shift.decision hq hc).2.2
  trivial

example {g : Four.Pair.Shift.Network} {N b : ℕ} {Z Q : ℕ → Prop} (hq : Four.Pair.Shift.Layout g N b Z Q) {r : ℕ} (h : Four.Pair.Shift.rate (Four.Pair.Shift.family N Q) r) (x : ℕ → ℕ) (inc : StrictMono x) : True := by
  let _target : Prop := Four.tetrahedron (Four.Pair.Shift.family N Q) 3 x (2*r+8)
  have _positive : Four.tetrahedron (Four.Pair.Shift.family N Q) 3 x (2*r+9) :=
    Four.Pair.Shift.game hq h inc
  fail_if_success
    have _changed : _target := Four.Pair.Shift.game hq h inc
  trivial

example {g : Four.Pair.Shift.Network} {N b : ℕ} {Z Q : ℕ → Prop} (hq : Four.Pair.Shift.Layout g N b Z Q) {r : ℕ} (h : Four.Pair.Shift.rate (Four.Pair.Shift.family N Q) r) : True := by
  let _target : Prop := restrictedOrder (Four.Pair.Shift.family N Q) = 4
  have _positive : restrictedOrder (Four.Pair.Shift.family N Q) = 3 :=
    Four.Pair.Shift.positive hq h
  fail_if_success
    have _changed : _target := Four.Pair.Shift.positive hq h
  trivial

example {N b T : ℕ} {Z Q : ℕ → Prop} (hq : Four.Pair.Shift.Layout Four.Pair.Shift.comb N b Z Q) (ht : 0 < T) (per : ∀ i ≥ N, Z (i+T) ↔ Z i) : True := by
  let _target : Prop := restrictedOrder (Four.Pair.Shift.family N Q) = 4 ↔ Four.Pair.Shift.probe (Four.Pair.Shift.family N Q) T
  have _positive : restrictedOrder (Four.Pair.Shift.family N Q) = 3 ↔ Four.Pair.Shift.probe (Four.Pair.Shift.family N Q) T :=
    (Four.Pair.Shift.finite_decision hq ht per).2.1
  fail_if_success
    have _changed : _target := (Four.Pair.Shift.finite_decision hq ht per).2.1
  trivial

example {N b T : ℕ} {Z Q : ℕ → Prop} (hq : Four.Pair.Shift.Layout Four.Pair.Shift.comb N b Z Q) (ht : 0 < T) (per : ∀ i ≥ N, Z (i+T) ↔ Z i) (test : Four.Pair.Shift.probe (Four.Pair.Shift.family N Q) T) (x : ℕ → ℕ) (inc : StrictMono x) : True := by
  let _target : Prop := Four.tetrahedron (Four.Pair.Shift.family N Q) 3 x 8
  have _positive : Four.tetrahedron (Four.Pair.Shift.family N Q) 3 x 9 :=
    (Four.Pair.Shift.finite_decision hq ht per).2.2.2 test x inc
  fail_if_success
    have _changed : _target := (Four.Pair.Shift.finite_decision hq ht per).2.2.2 test x inc
  trivial

example (m : ℕ) (hm : m ≤ 8) : True := by
  let _target : Prop := Four.tetrahedron (Four.Pair.Shift.family 0 Four.Pair.Shift.Sharp.Q) 3 Four.Pair.Shift.Eight.x m
  have _positive : ¬ Four.tetrahedron (Four.Pair.Shift.family 0 Four.Pair.Shift.Sharp.Q) 3 Four.Pair.Shift.Eight.x m :=
    Four.Pair.Shift.Sharp.exclude_le hm
  fail_if_success
    have _changed : _target := Four.Pair.Shift.Sharp.exclude_le hm
  trivial

example {g : Four.Pair.Shift.Network} {N b : ℕ} {Z Q : ℕ → Prop} (hq : Four.Pair.Shift.Layout g N b Z Q) {r : ℕ} (h : Four.Pair.Shift.rate (Four.Pair.Shift.family N Q) r) (x : ℕ → ℕ) (inc : StrictMono x) : True := by
  let _target : Prop := Four.Pair.Shift.Tree N x (2*r+9) 3 (fun R => ¬R 0 ∧ Four.Pair.pairs R = Four.Pair.pairs Q)
  have _positive : Four.Pair.Shift.Tree N x (2*r+9) 4 (fun R => ¬R 0 ∧ Four.Pair.pairs R = Four.Pair.pairs Q) :=
    Four.Pair.Shift.four_bits hq h inc
  fail_if_success
    have _changed : _target := Four.Pair.Shift.four_bits hq h inc
  trivial

example (g : Four.Pair.Shift.Network) (N : ℕ) {b : ℕ} (hb : 0 < b) (bb : b < 17) : True := by
  let _target : Prop := Four.Pair.Shift.Tree N (Four.Pair.Shift.Strategy.x N) 9 3 (fun R => Four.Pair.Shift.Layout g N b (fun _ => False) R)
  have _positive : ¬ Four.Pair.Shift.Tree N (Four.Pair.Shift.Strategy.x N) 9 3 (fun R => Four.Pair.Shift.Layout g N b (fun _ => False) R) :=
    Four.Pair.Shift.not_three g N hb bb le_rfl 9
  fail_if_success
    have _changed : _target := Four.Pair.Shift.not_three g N hb bb le_rfl 9
  trivial

#print axioms Erdos338.Four.Lens.escape
#print axioms Erdos338.Four.Lens.of_colouring
#print axioms Erdos338.Four.Lens.safe_of_six
#print axioms Erdos338.Four.Lens.mix_bound
#print axioms Erdos338.Four.Lens.move
#print axioms Erdos338.Four.Lens.prefix_game
#print axioms Erdos338.Four.Lens.all_game
#print axioms Erdos338.Four.Lens.late_meet
#print axioms Erdos338.Four.Lens.different
#print axioms Erdos338.Four.Lens.slot_mem
#print axioms Erdos338.Four.Lens.slot_P
#print axioms Erdos338.Four.Lens.slot_Q
#print axioms Erdos338.Four.Lens.center_mem
#print axioms Erdos338.Four.Lens.columns
#print axioms Erdos338.Four.Lens.slot_prefix
#print axioms Erdos338.Four.Lens.slot_three
#print axioms Erdos338.Four.Lens.slot_near
#print axioms Erdos338.Four.Lens.slot_choice
#print axioms Erdos338.Four.Lens.atP
#print axioms Erdos338.Four.Lens.atQ
#print axioms Erdos338.Four.Lens.row_cases
#print axioms Erdos338.Four.Lens.ordinary
#print axioms Erdos338.Four.Lens.four
#print axioms Erdos338.Four.Lens.fails
#print axioms Erdos338.Four.Lens.route
#print axioms Erdos338.Four.Lens.least
#print axioms Erdos338.Four.Lens.hole_bad
#print axioms Erdos338.Four.Lens.supply
#print axioms Erdos338.Four.Lens.local_force
#print axioms Erdos338.Four.Lens.force
#print axioms Erdos338.Four.Lens.read
#print axioms Erdos338.Four.Lens.positive
#print axioms Erdos338.Four.Lens.negative
#print axioms Erdos338.Four.Lens.decision
#print axioms Erdos338.Four.Lens.point_strict
#print axioms Erdos338.Four.Lens.point_even
#print axioms Erdos338.Four.Lens.digit_six
#print axioms Erdos338.Four.Lens.Mask.read_col
#print axioms Erdos338.Four.Lens.Mask.nonzero
#print axioms Erdos338.Four.Lens.Mask.split_col
#print axioms Erdos338.Four.Lens.Mask.fixed
#print axioms Erdos338.Four.Lens.Window.sparse
#print axioms Erdos338.Four.Lens.Window.even
#print axioms Erdos338.Four.Lens.Window.neatP
#print axioms Erdos338.Four.Lens.Window.neatPacket
#print axioms Erdos338.Four.Lens.Window.packet_point
#print axioms Erdos338.Four.Lens.Window.big_pair
#print axioms Erdos338.Four.Lens.Window.active_bound
#print axioms Erdos338.Four.Lens.Window.unique_pair
#print axioms Erdos338.Four.Lens.Window.optional
#print axioms Erdos338.Four.Lens.Window.data
#print axioms Erdos338.Four.Lens.Window.distinct
#print axioms Erdos338.Four.Lens.Window.window_decision
#print axioms Erdos338.Four.Lens.Window.packet_rank
#print axioms Erdos338.Four.Lens.Window.packet_positive
#print axioms Erdos338.Four.Lens.Window.first_section
#print axioms Erdos338.Four.Lens.Window.toggle
#print axioms Erdos338.Four.Lens.Window.collides
#print axioms Erdos338.Four.Lens.Window.hidden
#print axioms Erdos338.Four.Lens.Window.other
#print axioms Erdos338.Four.Lens.Window.other_prefix
#print axioms Erdos338.Four.Lens.Window.negative_probe
#print axioms Erdos338.Four.Lens.Window.sample
#print axioms Erdos338.Four.Lens.Window.distinguish
#print axioms Erdos338.Four.Lens.Twin.cols
#print axioms Erdos338.Four.Lens.Twin.no_mark
#print axioms Erdos338.Four.Lens.Twin.one_colour
#print axioms Erdos338.Four.Lens.Twin.two_colours
#print axioms Erdos338.Four.Lens.Twin.top
#print axioms Erdos338.Four.Lens.Twin.orders
#print axioms Erdos338.Four.Lens.Twin.failure_iff
#print axioms Erdos338.Four.Lens.Twin.same
#print axioms Erdos338.Four.Lens.Twin.low
#print axioms Erdos338.Four.Lens.mono
#print axioms Erdos338.Four.Lens.twins
#print axioms Erdos338.Four.Lens.no_location_rule

example {P Q H : ℕ → Prop} (c : Four.Lens.Columns P Q H) (e : Four.Lens.allEven P) (s : Four.Lens.uniqueSix P) (sp : Four.Lens.separated P Q) (h : ∃ K, ∀ i, H i → i ≤ K) : True := by
  let _target : Prop := basisOrder (Four.Lens.basis P Q H) = 2
  have _positive : basisOrder (Four.Lens.basis P Q H) = 3 :=
    (Four.Lens.decision c e s sp h).1
  fail_if_success
    have _changed : _target := (Four.Lens.decision c e s sp h).1
  trivial

example {P Q H : ℕ → Prop} (c : Four.Lens.Columns P Q H) (e : Four.Lens.allEven P) (s : Four.Lens.uniqueSix P) (sp : Four.Lens.separated P Q) (h : ∃ K, ∀ i, H i → i ≤ K) : True := by
  let _target : Prop := restrictedOrder (Four.Lens.basis P Q H) = basisOrder (Four.Lens.basis P Q H) ↔ ¬Four.Lens.criterion (Four.Lens.basis P Q H)
  have _positive : restrictedOrder (Four.Lens.basis P Q H) = basisOrder (Four.Lens.basis P Q H) ↔ Four.Lens.criterion (Four.Lens.basis P Q H) :=
    (Four.Lens.decision c e s sp h).2.1
  fail_if_success
    have _changed : _target := (Four.Lens.decision c e s sp h).2.1
  trivial

example {P Q H : ℕ → Prop} (c : Four.Lens.Columns P Q H) (e : Four.Lens.allEven P) (s : Four.Lens.uniqueSix P) (sp : Four.Lens.separated P Q) (h : ∃ K, ∀ i, H i → i ≤ K) : True := by
  let _target : Prop := Four.Lens.criterion (Four.Lens.basis P Q H) → restrictedOrder (Four.Lens.basis P Q H) = 4
  have _positive : ¬Four.Lens.criterion (Four.Lens.basis P Q H) → restrictedOrder (Four.Lens.basis P Q H) = 4 :=
    (Four.Lens.decision c e s sp h).2.2
  fail_if_success
    have _changed : _target := (Four.Lens.decision c e s sp h).2.2
  trivial

example {P Q H : ℕ → Prop} (c : Four.Lens.Columns P Q H) (e : Four.Lens.allEven P) (s : Four.Lens.safe P) (r : ℕ) (u : Four.Lens.bound P Q H r) (x : ℕ → ℕ) (inc : StrictMono x) (g : ∀ i < 2*r+5, Four.collision (Four.Lens.basis P Q H) 3 (x i)) : True := by
  let _target : Prop := Four.tetrahedron (Four.Lens.basis P Q H) 3 x (2*r+4)
  have _positive : Four.tetrahedron (Four.Lens.basis P Q H) 3 x (2*r+5) :=
    Four.Lens.force c e s u inc g
  fail_if_success
    have _changed : _target := Four.Lens.force c e s u inc g
  trivial

example {P Q H : ℕ → Prop} (c : Four.Lens.Columns P Q H) (e : Four.Lens.allEven P) (s : Four.Lens.safe P) (r : ℕ) (u : Four.Lens.bound P Q H r) (x : ℕ → ℕ) (inc : StrictMono x) (g : ∀ i < 2*r+5, Four.collision (Four.Lens.basis P Q H) 3 (x i)) : True := by
  let _target : Prop := Four.tetrahedron (Four.Lens.basis P Q H) 2 x (2*r+5)
  have _positive : Four.tetrahedron (Four.Lens.basis P Q H) 3 x (2*r+5) :=
    Four.Lens.force c e s u inc g
  fail_if_success
    have _changed : _target := Four.Lens.force c e s u inc g
  trivial

example (N : ℕ) : True := by
  let _target : Prop := restrictedOrder (Four.Lens.Window.A N (Four.Lens.Window.P N)) = 3
  have _positive : restrictedOrder (Four.Lens.Window.A N (Four.Lens.Window.P N)) = 4 :=
    Four.Lens.Window.other N
  fail_if_success
    have _changed : _target := Four.Lens.Window.other N
  trivial

example (N : ℕ) : True := by
  let _target : Prop := Four.Lens.sectionBound (Four.Lens.Window.P N) (Four.Lens.Window.Q N (Four.Lens.Window.P N)) (fun _ => False) (Four.Lens.point N N) 0
  have _positive : Four.Lens.sectionBound (Four.Lens.Window.P N) (Four.Lens.Window.Q N (Four.Lens.Window.P N)) (fun _ => False) (Four.Lens.point N N) 1 :=
    Four.Lens.Window.first_section N (Four.Lens.Window.P N)
  fail_if_success
    have _changed : _target := Four.Lens.Window.first_section N (Four.Lens.Window.P N)
  trivial

example  : True := by
  let _target : Prop := Four.Lens.Twin.sizeWorks 0 7
  have _positive : Four.Lens.Twin.sizeWorks 1 7 :=
    Four.Lens.Twin.top.1
  fail_if_success
    have _changed : _target := Four.Lens.Twin.top.1
  trivial

example  : True := by
  let _target : Prop := Four.Lens.Twin.sizeWorks 1 9
  have _positive : Four.Lens.Twin.sizeWorks 0 9 :=
    Four.Lens.Twin.top.2
  fail_if_success
    have _changed : _target := Four.Lens.Twin.top.2
  trivial

example  : True := by
  let _target : Prop := ¬Four.Lens.Twin.sizeWorks 0 6
  have _positive : ¬Four.Lens.Twin.sizeWorks 1 6 :=
    Four.Lens.Twin.low.1
  fail_if_success
    have _changed : _target := Four.Lens.Twin.low.1
  trivial

example  : True := by
  let _target : Prop := ¬Four.Lens.Twin.sizeWorks 1 8
  have _positive : ¬Four.Lens.Twin.sizeWorks 0 8 :=
    Four.Lens.Twin.low.2
  fail_if_success
    have _changed : _target := Four.Lens.Twin.low.2
  trivial
