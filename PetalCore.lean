module

public import Petal

/-! Choose a root of maximal cardinality admitting arbitrarily large exceptional sums. -/
@[expose] public section
set_option autoImplicit false
namespace Erdos338.Overlap
open Finset

variable {A : Set ℕ} {h : ℕ} {R : Multiset ℕ}

theorem positive_part (S : Multiset ℕ) :
    (S.filter (fun a => 0 < a)).sum = S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    by_cases p : 0 < a
    · simp [p,ih]
    have : a = 0 := by omega
    simp [this,ih]

/-- A positive ordinary representation, with no distinct representation in budget. -/
structure Exceptional (A : Set ℕ) (h : ℕ) (S : Multiset ℕ) : Prop where
  allowed : ∀ a ∈ S, a ∈ A ∧ 0 < a
  size : S.card ≤ h
  bad : S.sum ∉ resSumset A h

/-- An admissible root has extensions of unbounded sum. -/
def ExtendsFar (A : Set ℕ) (h : ℕ) (R : Multiset ℕ) : Prop :=
  ∀ n : ℕ, ∃ P : Multiset ℕ, Exceptional A h (R + P) ∧ n < (R + P).sum

theorem empty_root (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h) :
    ExtendsFar A h 0 := by
  intro n
  by_contra fail
  apply hr
  obtain ⟨r,after⟩ := Filter.eventually_atTop.mp ho
  refine Filter.eventually_atTop.mpr ⟨max r (n+1), fun m b => ?_⟩
  obtain ⟨S,ok,sz,v⟩ := after m (le_trans (le_max_left _ _) b)
  change m ∈ resSumset A h
  by_contra missing
  apply fail
  let P := S.filter (fun a => 0 < a)
  have sum : P.sum = m := (positive_part S).trans v
  refine ⟨P,?_⟩
  rw [zero_add]
  exact ⟨⟨fun a u => ⟨ok a (Multiset.mem_filter.mp u).1,(Multiset.mem_filter.mp u).2⟩,
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans sz,by rwa [sum]⟩,by omega⟩

theorem maximal_root (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h) :
    ∃ R : Multiset ℕ, ExtendsFar A h R ∧ ∀ a : ℕ, ¬ ExtendsFar A h (a ::ₘ R) := by
  classical
  let good (n : ℕ) := ∃ R : Multiset ℕ, R.card = n ∧ ExtendsFar A h R
  have init : good 0 := ⟨0,rfl,empty_root ho hr⟩
  obtain ⟨R,sz,large⟩ := Nat.findGreatest_spec (P := good) (Nat.zero_le h) init
  refine ⟨R,large,?_⟩
  intro a more
  obtain ⟨P,e,_⟩ := more 0
  have b := e.size
  rw [Multiset.card_add] at b
  have bound : (a ::ₘ R).card ≤ h := by omega
  have gt : Nat.findGreatest good h < (a ::ₘ R).card := by
    rw [Multiset.card_cons,sz]
    omega
  exact Nat.findGreatest_is_greatest gt bound ⟨_,rfl,more⟩

/-- Beyond a threshold all extensions of a maximal root avoid any prescribed
initial segment. A recurring symbol could have been moved into the root. -/
theorem avoid_initial (stop : ∀ a : ℕ, ¬ ExtendsFar A h (a ::ₘ R)) (b : ℕ) :
    ∃ n : ℕ, ∀ P : Multiset ℕ, Exceptional A h (R + P) → n < (R + P).sum →
      ∀ a ∈ P, b < a := by
  have avoid (a : ℕ) :
      ∃ n : ℕ, ∀ P : Multiset ℕ, Exceptional A h (R + P) → n < (R + P).sum → a ∉ P := by
    by_contra! h
    apply stop a
    intro n
    obtain ⟨P,e,gt,m⟩ := h n
    refine ⟨P.erase a,?_⟩
    rw [Multiset.cons_add, ← Multiset.add_cons, Multiset.cons_erase m]
    exact ⟨e,gt⟩
  induction b with
  | zero =>
    exact ⟨0,fun _ e _ a r => (e.allowed a (Multiset.mem_add.mpr (.inr r))).2⟩
  | succ b ih =>
    obtain ⟨n,f⟩ := ih
    obtain ⟨m,g⟩ := avoid (b+1)
    refine ⟨max n m,?_⟩
    intro P e gt a r
    have lower := f P e (by omega) a r
    have ne : a ≠ b+1 := fun t => g P e (by omega) (t ▸ r)
    omega

/-- The selected petal can simultaneously avoid small symbols and have large total. -/
theorem far_petals (ho : HasOrder A h) (hr : ¬ HasRestrictedOrder A h) :
    ∃ R : Multiset ℕ, ∀ b : ℕ, ∃ P : Multiset ℕ, Exceptional A h (R + P) ∧
      b < (R + P).sum ∧ ∀ a ∈ P, b < a := by
  obtain ⟨R,large,stop⟩ := maximal_root ho hr
  refine ⟨R,fun b => ?_⟩
  obtain ⟨n,u⟩ := avoid_initial stop b
  obtain ⟨P,e,t⟩ := large (max n b)
  exact ⟨P,e,by omega,u P e (by omega)⟩

end Erdos338.Overlap
