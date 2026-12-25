import Machines
import Equality

/-! The global upper bound uses a chain of F-sigma sets with alternating
    first-entry parity. Nonbases are not in the equality locus. -/
noncomputable section
namespace Erdos338.Rank

open Filter

def Fsigma (A : Set Tape) :=
  ∃ D : ℕ → Set Tape, (∀ t, IsClosed (D t)) ∧ ∀ x, x ∈ A ↔ ∃ t, x ∈ D t

def firstOdd (C : ℕ → Set Tape) : Set Tape :=
  {x | ∃ k : ℕ, x ∈ C (2*k+1) ∧ x ∉ C (2*k)}

def DifferenceOmega (A : Set Tape) :=
  ∃ C : ℕ → Set Tape, Monotone C ∧ (∀ j, Fsigma (C j)) ∧ A = firstOdd C

def equalOrder : Set Tape :=
  {x | (∃ h, HasOrder (toSet x) h) ∧ restrictedOrder (toSet x) = basisOrder (toSet x)}

theorem positive_order {A : Set ℕ} {h : ℕ} (ht : HasOrder A h) : 0 < h := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  obtain ⟨S,_,hc,he⟩ := hN (N+1) (by omega)
  by_contra! hle
  have hh : S = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [hh, Multiset.sum_zero] at he
  omega

theorem equal_iff (x : Tape) :
    x ∈ equalOrder ↔ ∃ k, HasRestrictedOrder (toSet x) (k+1) ∧ ¬ HasOrder (toSet x) k := by
  classical
  constructor
  · rintro ⟨h,he⟩
    have hm := Nat.find_spec h
    have hp := positive_order hm
    refine ⟨Nat.find h - 1, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hp]
      exact attained_restricted (he.le.trans (basisOrder_le hm))
    exact Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  rintro ⟨k,hr,ho⟩
  have hi := hasOrder_of_hasRestrictedOrder hr
  refine ⟨⟨k+1,hi⟩, le_antisymm ((restrictedOrder_le hr).trans ?_)
    (ordinary_le_restricted _)⟩
  refine le_iInf fun h => le_iInf fun ht => ENat.natCast_le_natCast.mpr ?_
  by_contra! hh
  exact ho (hasOrder_mono (Nat.le_of_lt_succ hh) ht)

def O (k m : ℕ) : Set Tape :=
  {x | ∃ S : Multiset ℕ, (∀ a ∈ S, a ∈ toSet x) ∧ S.card ≤ k ∧ S.sum = m}

def R (k m : ℕ) : Set Tape :=
  {x | ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ toSet x) ∧ S.card ≤ k ∧ ∑ a ∈ S, a = m}

theorem closed_local {A : Set Tape} (s : ℕ)
    (h : ∀ x y, agree s x y → y ∈ A → x ∈ A) : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  exact ⟨{y : Tape | agree s x y},fun y he hy => hx (h x y he hy),
    cylinder_open s x,fun _ _ => rfl⟩

theorem closed_O (k m : ℕ) : IsClosed (O k m) := by
  apply closed_local (m+1)
  rintro x y he ⟨S,hs,hc,hm⟩
  refine ⟨S,?_,hc,hm⟩
  intro a ha
  have ham := (Multiset.le_sum_of_mem ha).trans hm.le
  change x a = true
  rw [he a (Nat.lt_succ_iff.mpr ham)]
  exact hs a ha

theorem closed_R (k m : ℕ) : IsClosed (R k m) := by
  apply closed_local (m+1)
  rintro x y he ⟨S,hs,hc,hm⟩
  refine ⟨S,?_,hc,hm⟩
  intro a ha
  have ham := (Multiset.le_sum_of_mem (show a ∈ S.val from ha)).trans
    ((Finset.sum_val S).trans hm).le
  change x a = true
  rw [he a (Nat.lt_succ_iff.mpr ham)]
  exact hs a ha

def tailSet (T : ℕ → Set Tape) (N : ℕ) : Set Tape := {x | ∀ m ≥ N, x ∈ T m}

theorem tailClosed {T : ℕ → Set Tape} (h : ∀ m, IsClosed (T m)) (N : ℕ) :
    IsClosed (tailSet T N) := by
  have he : tailSet T N = ⋂ m, ⋂ (_ : N ≤ m), T m := by
    ext x
    simp [tailSet]
  rw [he]
  exact isClosed_iInter fun m => isClosed_iInter fun _ => h m

def chain (i : ℕ) : Set Tape :=
  {x | HasOrder (toSet x) (i/2) ∨ HasRestrictedOrder (toSet x) ((i+1)/2)}

theorem chain_mono : Monotone chain := by
  intro i j hij x hx
  rcases hx with ho | hr
  · exact Or.inl (hasOrder_mono (by omega) ho)
  exact Or.inr (hasRestrictedOrder_mono (by omega) hr)

theorem chain_F (i : ℕ) : Fsigma (chain i) := by
  refine ⟨fun n => tailSet (O (i/2)) n ∪ tailSet (R ((i+1)/2)) n,
    fun n => (tailClosed (closed_O _) n).union (tailClosed (closed_R _) n), ?_⟩
  intro x
  constructor
  · rintro (ho|hr)
    · obtain ⟨n,hn⟩ := eventually_atTop.mp ho
      exact ⟨n,Or.inl hn⟩
    obtain ⟨n,hn⟩ := eventually_atTop.mp hr
    exact ⟨n,Or.inr hn⟩
  rintro ⟨n,ho|hr⟩
  · exact Or.inl (eventually_atTop.mpr ⟨n,ho⟩)
  exact Or.inr (eventually_atTop.mpr ⟨n,hr⟩)

theorem upper_identity : equalOrder = firstOdd chain := by
  ext x
  rw [equal_iff]
  apply exists_congr
  intro k
  change _ ↔ (HasOrder (toSet x) ((2*k+1)/2) ∨
    HasRestrictedOrder (toSet x) ((2*k+1+1)/2)) ∧
    ¬ (HasOrder (toSet x) ((2*k)/2) ∨ HasRestrictedOrder (toSet x) ((2*k+1)/2))
  rw [show (2*k+1)/2 = k by omega, show (2*k+1+1)/2 = k+1 by omega,
    show (2*k)/2 = k by omega]
  constructor
  · exact fun ⟨hr,ho⟩ => ⟨Or.inr hr, fun h => ho (h.elim id hasOrder_of_hasRestrictedOrder)⟩
  rintro ⟨h,hn⟩
  exact ⟨h.resolve_left (fun o => hn (Or.inl o)), fun ho => hn (Or.inl ho)⟩

theorem upper_global : DifferenceOmega equalOrder :=
  ⟨chain,chain_mono,chain_F,upper_identity⟩

end Erdos338.Rank
