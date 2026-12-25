import RankUpper

/-! Exact global Wadge classification of equality of finite additive orders.
    The fixed-order FIN obstruction is Rahim Iqbal's. The growing gaps here
    implement the alternating order pairs suggested in Claude's project note. -/
noncomputable section
namespace Erdos338.Rank

open Filter

def tapeOf (F : Pieces) (x : Tape) := bits (fun s => height F x s + 1)

theorem legal_height (F : Pieces) (x : Tape) : legal (fun s => height F x s + 1) :=
  fun s => Nat.succ_le_succ (height_bound F x s)

theorem continuous_tapeOf (F : Pieces) : Continuous (tapeOf F) := by
  apply bits_continuous
  intro s x y h
  exact congrArg Nat.succ (height_local F h)

theorem exact_even {F : Pieces} (hc : ∀ j l, IsClosed (F j l)) (x : Tape) (i : ℕ) :
    HasOrder (toSet (tapeOf F x)) (i+2) ↔ arrived F x (2*i) := by
  rw [tapeOf, order_iff (legal_height F x), ← height_test hc]
  apply Filter.eventually_congr
  exact Eventually.of_forall fun s => by unfold ord; omega

theorem exact_odd {F : Pieces} (hc : ∀ j l, IsClosed (F j l)) (x : Tape) (i : ℕ) :
    HasRestrictedOrder (toSet (tapeOf F x)) (i+3) ↔ arrived F x (2*i+1) := by
  rw [tapeOf, restricted_iff (legal_height F x), ← height_test hc]
  apply Filter.eventually_congr
  exact Eventually.of_forall fun s => by unfold sep; omega

theorem forced_three {F : Pieces} {x : Tape} {k : ℕ}
    (h : HasRestrictedOrder (toSet (tapeOf F x)) k) : 3 ≤ k := by
  rw [tapeOf, restricted_iff (legal_height F x)] at h
  obtain ⟨s,hs⟩ := h.exists
  unfold sep at hs
  omega

theorem lower_identity {F : Pieces} (hc : ∀ j l, IsClosed (F j l)) (x : Tape) :
    tapeOf F x ∈ equalOrder ↔ ∃ i, arrived F x (2*i+1) ∧ ¬ arrived F x (2*i) := by
  rw [equal_iff]
  constructor
  · rintro ⟨k,hr,ho⟩
    have hh := forced_three hr
    refine ⟨k-2,(exact_odd hc x _).mp ?_,fun h => ho ?_⟩
    · rw [show k-2+3 = k+1 by omega]
      exact hr
    have hm := (exact_even hc x _).mpr h
    rwa [show k-2+2 = k by omega] at hm
  rintro ⟨i,hr,ho⟩
  exact ⟨i+2,(exact_odd hc x i).mpr hr,fun h => ho ((exact_even hc x i).mp h)⟩

theorem pieces_match {C : ℕ → Set Tape} (hm : Monotone C)
    {F : Pieces} (he : ∀ j x, x ∈ C j ↔ ∃ t, x ∈ F j t) (x : Tape) (i : ℕ) :
    arrived F x i ↔ x ∈ C i := by
  constructor
  · rintro ⟨j,hj,t,ht⟩
    exact hm hj ((he j x).mpr ⟨t,ht⟩)
  intro h
  exact ⟨i,le_rfl,(he i x).mp h⟩

/-- All order tests of the image with budgets at least two (three for the
    restricted test) read the specified columns, simultaneously. -/
theorem encode_chain {C : ℕ → Set Tape} (hm : Monotone C) (hf : ∀ i, Fsigma (C i)) :
    ∃ f : Tape → Tape, Continuous f ∧ firstOdd C = f ⁻¹' equalOrder ∧
      ∀ x i, (HasOrder (toSet (f x)) (i+2) ↔ x ∈ C (2*i)) ∧
        (HasRestrictedOrder (toSet (f x)) (i+3) ↔ x ∈ C (2*i+1)) := by
  unfold Fsigma at hf
  choose F hc he using hf
  refine ⟨tapeOf F,continuous_tapeOf F,?_,?_⟩
  · ext x
    rw [Set.mem_preimage, lower_identity hc]
    apply exists_congr
    intro i
    rw [pieces_match hm he, pieces_match hm he]
  exact fun x i => ⟨(exact_even hc x i).trans (pieces_match hm he _ _),
    (exact_odd hc x i).trans (pieces_match hm he _ _)⟩

/-- D_omega(Sigma^0_2)-completeness with the increasing-chain convention.
    Nonbases lie outside the equality locus. -/
theorem exact_global_rank :
    DifferenceOmega equalOrder ∧
    ∀ A : Set Tape, DifferenceOmega A → ∃ f : Tape → Tape, Continuous f ∧
      ∀ x, x ∈ A ↔ (∃ h, HasOrder (toSet (f x)) h) ∧
        restrictedOrder (toSet (f x)) = basisOrder (toSet (f x)) := by
  refine ⟨upper_global,?_⟩
  rintro A ⟨C,hm,hf,rfl⟩
  obtain ⟨f,hc,he,_⟩ := encode_chain hm hf
  exact ⟨f,hc,fun x => Set.ext_iff.mp he x⟩

end Erdos338.Rank
