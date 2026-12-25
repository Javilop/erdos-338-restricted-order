import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A counting lemma for tests which can be preserved by retaining
a bounded number of exceptional elements. The test itself need not
be monotone. All arguments work over infinite types. -/

namespace Erdos338.Probes
open Finset
variable {α β : Type*}

/-- U records deleted labels and W records positive witnesses to be kept. -/
def Persists (P : Finset α → Prop) (K : ℕ) : Prop :=
  ∀ U, P U → ∃ W : Finset α, W.card ≤ K ∧ Disjoint U W ∧
    ∀ V, U ⊆ V → Disjoint V W → P V

/-- All other extensions may be ignored. -/
def MinimalFailure (P : Finset α → Prop) (V : Finset α) : Prop :=
  ¬ P V ∧ ∀ S : Finset α, S ⊂ V → P S

theorem leaf_bound {P : Finset α → Prop} {K : ℕ} (hP : Persists P K)
    (d : ℕ) (U : Finset α) (F : Finset (Finset α))
    (hf : ∀ V ∈ F, U ⊆ V ∧ V.card = U.card + d ∧ MinimalFailure P V) :
    F.card ≤ K ^ d := by
  classical
  induction d generalizing U F with
  | zero =>
    have sub : F ⊆ {U} := by
      intro V hV
      obtain ⟨inc, eq, _⟩ := hf V hV
      exact mem_singleton.mpr (eq_of_subset_of_card_le inc (by omega)).symm
    simpa using card_le_card sub
  | succ d ih =>
    obtain h | h := F.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨V, hV⟩ := h
    obtain ⟨inc, eq, _, ok⟩ := hf V hV
    have hu : P U := ok U ⟨inc, fun e => by have := card_le_card e; omega⟩
    obtain ⟨W, small, dis, keep⟩ := hP U hu
    let T : α → Finset (Finset α) := fun a => F.filter (a ∈ ·)
    have sub : F ⊆ W.biUnion T := by
      intro Y hY
      obtain ⟨inside, _, bad, _⟩ := hf Y hY
      have clash : ¬ Disjoint Y W := fun no => bad (keep Y inside no)
      obtain ⟨a, ay, aw⟩ := not_disjoint_iff.mp clash
      exact mem_biUnion.mpr ⟨a, aw, mem_filter.mpr ⟨hY, ay⟩⟩
    have step : ∀ a ∈ W, (T a).card ≤ K ^ d := by
      intro a aw
      have na : a ∉ U := fun au => disjoint_left.mp dis au aw
      apply ih (insert a U)
      intro Y hY
      obtain ⟨f, ay⟩ := mem_filter.mp hY
      obtain ⟨inside, sz, fail⟩ := hf Y f
      exact ⟨insert_subset ay inside, by rw [card_insert_of_notMem na]; omega, fail⟩
    calc
      F.card ≤ (W.biUnion T).card := card_le_card sub
      _ ≤ ∑ a ∈ W, (T a).card := card_biUnion_le
      _ ≤ ∑ _a ∈ W, K ^ d := sum_le_sum step
      _ = W.card * K ^ d := by simp
      _ ≤ K * K ^ d := Nat.mul_le_mul_right _ small
      _ = K ^ (d+1) := by rw [pow_succ, Nat.mul_comm]

/-- Every deletion of size d that violates one of the conditions, and
none of whose proper subsets do, is charged to an individual test. -/
theorem obstruction_bound (I : Finset β) (P : β → Finset α → Prop)
    (F : Finset (Finset α)) (K d : ℕ)
    (hp : ∀ i ∈ I, Persists (P i) K)
    (size : ∀ V ∈ F, V.card = d)
    (sound : ∀ V ∈ F, ∃ i ∈ I, ¬ P i V)
    (complete : ∀ V ∈ F, ∀ S : Finset α, S ⊂ V → ∀ i ∈ I, P i S) :
    F.card ≤ I.card * K ^ d := by
  classical
  let T (i : β) := F.filter (fun V => ¬ P i V)
  have sub : F ⊆ I.biUnion T := by
    intro V hV
    obtain ⟨i, hi, no⟩ := sound V hV
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hV, no⟩⟩
  have step : ∀ i ∈ I, (T i).card ≤ K ^ d := by
    intro i hi
    apply leaf_bound (hp i hi) d ∅
    intro V hV
    obtain ⟨f, no⟩ := mem_filter.mp hV
    exact ⟨empty_subset _, by simp [size V f], no, fun S e => complete V f S e i hi⟩
  calc
    F.card ≤ (I.biUnion T).card := card_le_card sub
    _ ≤ ∑ i ∈ I, (T i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, K ^ d := sum_le_sum step
    _ = I.card * K ^ d := by simp

end Erdos338.Probes
