import StencilCode
import PetalGap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Every deterministic test of at most k+1 groups can miss all the individual weights. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Stencil
open Finset

variable {k : ℕ} {U J : Finset ℕ} {T : Finset (Finset ℕ)}

def digit (k j : ℕ) := (4*k)^j

def label (k j : ℕ) := k * digit k j

def gain (k : ℕ) (U : Finset ℕ) (i : ℕ) :=
  if i ∈ U then digit k (k+2*i+1) - digit k (k+2*i) else 0

def initial (k : ℕ) (U : Finset ℕ) := ∑ j ∈ code k U ∅, digit k j

def row (k : ℕ) (U : Finset ℕ) (i : ℕ) := initial k U + k * gain k U i

theorem digit_gap (p : 0 < k) (i j : ℕ) (h : i < j) : 2*k * digit k i < digit k j := by
  have b : 0 < 4*k := by omega
  unfold digit
  calc
    _ < 4*k * (4*k)^i := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos b)
    _ = (4*k)^(i+1) := Nat.pow_succ'.symm
    _ ≤ _ := Nat.pow_le_pow_right b h

theorem label_strong (p : 0 < k) : Strong (label k) k := by
  apply strong_of_gap p
  intro i j h
  unfold label
  rw [← Nat.mul_assoc,Nat.mul_comm (2*k) k,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (digit_gap p i j h) p

/-- Equality to an individual label would make a set of k distinct
digits plus k copies of one digit equal two packets of k equal digits.
A member of the set has multiplicity 1 modulo k on only one side. -/
theorem row_distinct (hk : 2 ≤ k) (s : U.card ≤ k) (i j : ℕ) : label k j ≠ row k U i := by
  intro bad
  let Q := code k U ∅
  have sz : Q.card = k := code_size s _
  obtain ⟨a,b,step⟩ : ∃ a b, gain k U i + digit k a = digit k b := by
    by_cases h : i ∈ U
    · have le : digit k (k+2*i) ≤ digit k (k+2*i+1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact ⟨k+2*i,k+2*i+1,by simp [gain,h,Nat.sub_add_cancel le]⟩
    exact ⟨0,0,by simp [gain,h]⟩
  let S := Q.val + Multiset.replicate k b
  let W := Multiset.replicate k j + Multiset.replicate k a
  have eq : (S.map (digit k)).sum = (W.map (digit k)).sum := by
    simp only [S,W,Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,
      Multiset.sum_replicate,Nat.nsmul_eq_mul,← sum_eq_multiset_sum]
    change initial k U + k*digit k b = label k j + k*digit k a
    rw [bad,row,← step,Nat.mul_add,Nat.add_assoc]
  have same : S = W := equal_indices (n:=2*k) (by omega) (digit_gap (by omega : 0 < k))
    le_rfl (by simp [S,sz,two_mul]) (by simp [W,two_mul]) eq
  obtain ⟨u,p⟩ := card_pos.mp (show 0 < Q.card by omega)
  have := Multiset.count_pos.mpr (show u ∈ Q.val from p)
  have := Multiset.nodup_iff_count_le_one.mp Q.nodup u
  have count := congrArg (Multiset.count u) same
  simp only [S,W,Multiset.count_add,Multiset.count_replicate] at count
  split_ifs at count <;> omega

theorem tag_sum (p : 0 < k) (U E : Finset ℕ) :
    (∑ i ∈ U, digit k (tag k E i)) =
      (∑ i ∈ U, digit k (tag k ∅ i)) + ∑ i ∈ E, gain k U i := by
  have exchange : (∑ i ∈ U, if i ∈ E then gain k U i else 0) = ∑ i ∈ E, gain k U i := by
    rw [← sum_filter]
    refine sum_subset (fun _ a => (mem_filter.mp a).2) ?_
    intro i a n
    have u : i ∉ U := fun h => n (mem_filter.mpr ⟨h,a⟩)
    simp [gain,u]
  rw [← exchange,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i h
  by_cases a : i ∈ E
  · have le : digit k (k+2*i) ≤ digit k (k+2*i+1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    simp [tag,gain,a,h,Nat.add_sub_of_le le]
  simp [tag,a]

theorem code_sum (p : 0 < k) (U E : Finset ℕ) (s : E.card = k) :
    (∑ j ∈ code k U E, label k j) = ∑ i ∈ E, row k U i := by
  unfold code label row initial
  rw [← mul_sum, sum_union (tag_disjoint _ _ _), sum_image (tag_inj _ _).injOn,
    tag_sum p, code, sum_union (tag_disjoint _ _ _), sum_image (tag_inj _ _).injOn,
    sum_add_distrib,sum_const,Nat.nsmul_eq_mul,s,← mul_sum,← Nat.add_assoc,Nat.mul_add]

/-- At most k+1 groups never force even one row coincidence in the
abstract exact inverse problem. The label sequence is independent of T. -/
theorem short_counterexample (hk : 2 ≤ k) (b : T.card ≤ k+1)
    (size : ∀ a ∈ T, a.card = k) :
    ∃ t φ, Patch T k (label k) t φ ∧ ∀ i j, label k j ≠ t i := by
  obtain ⟨U,u,separate⟩ := separator T
  have s : U.card ≤ k := by omega
  have p : 0 < k := by omega
  refine ⟨row k U,code k U,⟨label_strong p,fun a _ => code_size s a,
    fun a h => code_sum p U a (size a h),code_inj separate k⟩,?_⟩
  exact row_distinct hk s

theorem no_short_test (hk : 2 ≤ k) (sub : T ⊆ J.powersetCard k)
    (detect : ∀ ⦃x t φ⦄, Patch T k x t φ → ∃ i j, x j = t i) :
    k+1 < T.card := by
  by_contra! h
  obtain ⟨t,φ,p,n⟩ := short_counterexample hk h
    (fun _ a => (mem_powersetCard.mp (sub a)).2)
  obtain ⟨i,j,e⟩ := detect p
  exact n i j e

end Erdos338.Overlap.Stencil
