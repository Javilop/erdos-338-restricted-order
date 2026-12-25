import Probes
import Mathlib.Data.Set.Basic

/-! Witness compression permits both positive and negative membership queries.
Each assignment has a numerical type. Only one successful assignment per
available type must survive, even when the remaining predicate ranges
over infinitely many tuples. -/
namespace Erdos338.Probes
open Finset
variable {α β γ : Type*}

def available (S : β → γ → Prop) (H : γ → Finset α → Prop)
    (U : Finset α) (b : β) : Prop := ∃ z, S b z ∧ H z U

/-- A negative member query can only become easier as U grows.
Real z can specify which positive labels to retain. -/
theorem signed_witness (positive : γ → Finset α) (negative : γ → Finset α → Prop)
    (S : β → γ → Prop) (K : ℕ) (size : ∀ z, (positive z).card ≤ K)
    (mono : ∀ z U V, U ⊆ V → negative z U → negative z V) (b : β) :
    Persists (fun U => available S
      (fun z V => Disjoint V (positive z) ∧ negative z V) U b) K := by
  intro U hU
  obtain ⟨z, hs, hd, hn⟩ := hU
  exact ⟨positive z, size z, hd, fun V uv dis => ⟨z, hs, dis, mono z U V uv hn⟩⟩

/-- Any monotone success condition on the attained types inherits
a bound depending on the alphabet size and positive witness budget. -/
theorem compress_types (I : Finset β) (P : β → Finset α → Prop)
    (G : Set β → Prop) {K : ℕ} (hP : ∀ i ∈ I, Persists (P i) K)
    (hg : ∀ a b, a ⊆ b → G a → G b) :
    Persists (fun U => G {i | i ∈ I ∧ P i U}) (I.card * K) := by
  classical
  intro U hu
  let J := I.filter (fun i => P i U)
  have get : ∀ i ∈ J, ∃ W : Finset α, W.card ≤ K ∧ Disjoint U W ∧
      ∀ V, U ⊆ V → Disjoint V W → P i V := by
    intro i hi
    have d := mem_filter.mp hi
    exact hP i d.1 U d.2
  have total : ∀ i, ∃ W : Finset α, W.card ≤ K ∧ Disjoint U W ∧
      (i ∈ J → ∀ V, U ⊆ V → Disjoint V W → P i V) := by
    intro i
    by_cases h : i ∈ J
    · obtain ⟨W, sz, ds, ext⟩ := get i h
      exact ⟨W, sz, ds, fun _ => ext⟩
    · exact ⟨∅, by simp, by simp, fun f => (h f).elim⟩
  choose W hw using total
  have sz : (J.biUnion W).card ≤ I.card * K := by
    calc
      _ ≤ ∑ j ∈ J, (W j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ J, K := sum_le_sum fun i _ => (hw i).1
      _ = J.card * K := by simp
      _ ≤ I.card * K := Nat.mul_le_mul_right _ (card_filter_le _ _)
  have dis : Disjoint U (J.biUnion W) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨i, _, d⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (hw i).2.1 hx d
  refine ⟨J.biUnion W, sz, dis, ?_⟩
  intro V uv dv
  apply hg _ _ _ hu
  intro i hi
  have hij : i ∈ J := mem_filter.mpr hi
  exact ⟨hi.1, (hw i).2.2 hij V uv
    (Disjoint.mono_right (show W i ⊆ J.biUnion W from
      fun _ hw' => mem_biUnion.mpr ⟨i, hij, hw'⟩) dv)⟩

end Erdos338.Probes
