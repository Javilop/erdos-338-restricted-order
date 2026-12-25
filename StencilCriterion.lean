import StencilDisplay

/-! A fixed pattern of linearly many group comparisons characterizes equality of orders. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

variable {A : Set ℕ} {h k : ℕ} {T : Finset (Finset ℕ)}

def Detects (k : ℕ) (T : Finset (Finset ℕ)) : Prop :=
  ∀ ⦃x t φ⦄, Patch T k x t φ → ∃ e ∈ T, ∃ u ∈ φ e, x u = t 0

theorem detector (pos : 0 < k) :
    ∃ T ⊆ (range (width k)).powersetCard k, T.card ≤ 5*k ∧ Detects k T :=
  template pos (by simp) (mem_range.mpr (by unfold width; omega))

theorem Detects.restricted (test : Detects k T) (hk : 2 ≤ k) (ho : HasOrder A h)
    (ok : infinite_test A h k T) : HasRestrictedOrder A h := by
  by_contra fail
  obtain ⟨R,P,f,s,e⟩ := bad_flower hk ho fail
  obtain ⟨Y,φ,d⟩ := ok R P f (fun i => no_repair (f.petals i (Set.mem_univ _)) (e i))
  have patch : Patch T k (mass R P) (fun i => (Y i).sum) φ := ⟨s,d.size,d.sums,d.inj⟩
  obtain ⟨_,_,u,_,eq⟩ := test patch
  obtain ⟨a,b⟩ := d.rows 0 (mem_range.mpr (by unfold width; omega))
  let S : Finset ℕ := ⟨Y 0,d.marked⟩
  exact e u ⟨S,a,b,(Finset.sum_val S).symm.trans eq.symm⟩

theorem Detects.equivalences (test : Detects k T)
    (sub : T ⊆ (range (width k)).powersetCard k) (hk : 2 ≤ k) (ho : HasOrder A h) :
    (HasRestrictedOrder A h ↔ finite_test A h k T) ∧
    (finite_test A h k T ↔ infinite_test A h k T) := by
  have good := fun h' : HasRestrictedOrder A h =>
    perfect_test sub (full_overlap h' (positive_order ho) k)
  have rev := test.restricted hk ho
  exact ⟨⟨good,fun p => rev (finite_to_infinite p)⟩,
    ⟨finite_to_infinite,fun p => good (rev p)⟩⟩

/-- Select the pattern before the alphabet and order are specified.
The same pattern works for the finite and infinite versions. -/
theorem single_pattern (hk : 2 ≤ k) :
    ∃ T ⊆ (range (width k)).powersetCard k, T.card ≤ 5*k ∧
    ∀ A : Set ℕ, ∀ h : ℕ, HasOrder A h →
      (HasRestrictedOrder A h ↔ finite_test A h k T) ∧
      (finite_test A h k T ↔ infinite_test A h k T) := by
  obtain ⟨T,sub,b,test⟩ := detector (show 0 < k by omega)
  exact ⟨T,sub,b,fun _ _ ho => test.equivalences sub hk ho⟩

/-- Take the arity arbitrarily far above h. The test only uses the low
root comparison and the groups with at least k surplus labels. -/
theorem single_gap (d : ℕ) (ho : HasOrder A h) (least : ∀ t, HasOrder A t → h ≤ t) :
    let k := h + d + 1
    ∃ T ⊆ (range (width k)).powersetCard k, T.card ≤ 5*k ∧
      (restrictedOrder A = basisOrder A ↔ infinite_test A h k T) := by
  let k := h + d + 1
  have hk : 2 ≤ k := by have := positive_order ho; unfold k; omega
  obtain ⟨T,sub,b,universal⟩ := single_pattern hk
  obtain ⟨a,c⟩ := universal A h ho
  refine ⟨T,sub,b,?_⟩
  rw [← c,← a]
  constructor
  · intro eq
    exact attained_restricted (eq.le.trans (basisOrder_le ho))
  · intro hr
    refine le_antisymm ((restrictedOrder_le hr).trans ?_) (ordinary_le_restricted _)
    exact le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr (least t ht)

end Erdos338.Overlap.Stencil
