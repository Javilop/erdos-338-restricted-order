import Mathlib.Data.ENat.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Multiset.Dedup
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
A structural reduction for Erdős problem 338(iii).
Only **ordinary** multisets are used in defining the closure.
-/
open Filter
namespace Erdos338

/-- Adjoin a reusable zero to pass between exactly and at most h entries. -/
def alphabet (A : Set ℕ) := insert 0 A

def properPair (A : Set ℕ) (a x y : ℕ) : Prop :=
  x ∈ alphabet A ∧ y ∈ alphabet A ∧ x < a ∧ a < y ∧ x + y = a+a

/-- A set closed under the progression rule with the optional weight budget n.
    Repetitions and unused entries of t are harmless. Each pair must hit t ∩ D. -/
def ClosedAt (A : Set ℕ) (h n : ℕ) (D : Set ℕ) : Prop :=
  ∀ a ∈ A, 0 < a → ∀ t : Multiset ℕ, t.card + 2 ≤ h → t.sum + (a+a) ≤ n →
    (∀ x y, properPair A a x y → (x ∈ D ∧ x ∈ t) ∨ (y ∈ D ∧ y ∈ t)) → a ∈ D

/-- The canonical least closed set. -/
def core (A : Set ℕ) (h n : ℕ) : Set ℕ :=
  {a | ∀ D, ClosedAt A h n D → a ∈ D}

theorem core_le {A : Set ℕ} {h n : ℕ} {D : Set ℕ} (hD : ClosedAt A h n D) :
    core A h n ⊆ D := fun _ ha => ha D hD

theorem core_closed (A : Set ℕ) (h n : ℕ) : ClosedAt A h n (core A h n) := by
  intro a ha hp t hc hs ht D hD
  apply hD a ha hp t hc hs
  intro x y he
  rcases ht x y he with ⟨hx, hx'⟩ | ⟨hy, hy'⟩
  · exact .inl ⟨hx D hD, hx'⟩
  · exact .inr ⟨hy D hD, hy'⟩

theorem core_bound {A : Set ℕ} {h n a : ℕ} (ha : a ∈ core A h n) :
    a ∈ A ∧ 0 < a ∧ a+a ≤ n ∧ 2 ≤ h := by
  apply ha {x | x ∈ A ∧ 0 < x ∧ x+x ≤ n ∧ 2 ≤ h}
  intro x hx xp t ht hn _
  exact ⟨hx, xp, by omega, by omega⟩

/-- Permitting at most one copy on D leaves the remaining multiplicities free. -/
def Quotas (D : Set ℕ) (m : Multiset ℕ) : Prop := ∀ a ∈ D, m.count a ≤ 1

def Ordinary (A : Set ℕ) (h n : ℕ) (m : Multiset ℕ) : Prop :=
  (∀ a ∈ m, a ∈ alphabet A) ∧ m.card ≤ h ∧ m.sum = n

def energy (m : Multiset ℕ) : ℕ := (m.map fun a => a * a).sum

@[simp] theorem energy_cons (a : ℕ) (m : Multiset ℕ) :
    energy (a ::ₘ m) = a*a + energy m := by simp [energy]

theorem energy_bound (m : Multiset ℕ) : energy m ≤ m.sum * m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [energy]
  | @cons a m ih =>
    rw [energy_cons, Multiset.sum_cons]
    nlinarith [Nat.zero_le (a*m.sum)]

private theorem split_two {a : ℕ} {m : Multiset ℕ} (hm : 1 < m.count a) :
    ∃ t, m = a ::ₘ a ::ₘ t := by
  have ha : a ∈ m := Multiset.count_pos.mp (by omega)
  have he : a ∈ m.erase a := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
  exact ⟨_, ((congrArg (fun t => a ::ₘ t) (Multiset.cons_erase he)).trans
    (Multiset.cons_erase ha)).symm⟩

private theorem update_quotas {D : Set ℕ} {a x y : ℕ} {t : Multiset ℕ}
    (hQ : Quotas D (a ::ₘ a ::ₘ t)) (hxy : x < y)
    (hx : ¬ (x ∈ D ∧ x ∈ t)) (hy : ¬ (y ∈ D ∧ y ∈ t)) :
    Quotas D (x ::ₘ y ::ₘ t) := by
  intro b hb
  have hm := hQ b hb
  simp only [Multiset.count_cons] at hm ⊢
  by_cases hbx : b = x
  · subst b
    have hz := Multiset.count_eq_zero.mpr (fun hm => hx ⟨hb, hm⟩)
    simp [hz, hxy.ne]
  by_cases hby : b = y
  · subst b
    have hz := Multiset.count_eq_zero.mpr (fun hm => hy ⟨hb, hm⟩)
    simp [hz, hbx]
  simp [hbx, hby]
  omega

private theorem gain {a x y : ℕ} (hx : x < a) (he : x+y = a+a) :
    a*a+a*a < x*x+y*y := by
  have hpos : 0 < (a-x)*(a-x) := Nat.mul_pos (by omega) (by omega)
  have ha : a = x+(a-x) := by omega
  have hy : y = x+(a-x)+(a-x) := by omega
  conv_lhs => rw [ha]
  conv_rhs => rw [hy]
  nlinarith

theorem repair {A D : Set ℕ} {h n : ℕ} (hD : ClosedAt A h n D)
    {m : Multiset ℕ} (hm : Ordinary A h n m) (hQ : Quotas D m) :
    ∃ s : Finset ℕ, (∀ a ∈ s, a ∈ A) ∧ s.card ≤ h ∧ ∑ a ∈ s, a = n := by
  classical
  let P (k : ℕ) := ∃ v, Ordinary A h n v ∧ Quotas D v ∧ energy v = k
  have hP : P (energy m) := ⟨m, hm, hQ, rfl⟩
  have hmle := energy_bound m
  rw [hm.2.2] at hmle
  obtain ⟨v, ⟨hIn, hCard, hSum⟩, hv, hMax⟩ := Nat.findGreatest_spec hmle hP
  have hsmall : ∀ a : ℕ, a ≠ 0 → v.count a ≤ 1 := by
    intro a ha
    by_contra! hmany
    obtain ⟨t, rfl⟩ := split_two hmany
    have haA : a ∈ A := (Set.mem_insert_iff.mp
      (hIn a (Multiset.mem_cons_self _ _))).resolve_left ha
    simp only [Multiset.card_cons, Multiset.sum_cons] at hCard hSum
    have had : a ∉ D := by
      intro hi
      have hh := hv a hi
      simp only [Multiset.count_cons_self] at hh
      omega
    apply had
    apply hD a haA (Nat.pos_of_ne_zero ha) t (by omega) (by omega)
    intro x y hp
    by_contra! hh
    rcases hp with ⟨hx, hy, hx', hy', he⟩
    have hxy : Quotas D (x ::ₘ y ::ₘ t) :=
      update_quotas hv (lt_trans hx' hy') (fun hz => hh.1 hz.1 hz.2)
        (fun hz => hh.2 hz.1 hz.2)
    have hsum' : (x ::ₘ y ::ₘ t).sum = n := by simp only [Multiset.sum_cons]; omega
    have he' : energy (x ::ₘ y ::ₘ t) ≤ n * n := by
      have := energy_bound (x ::ₘ y ::ₘ t)
      rwa [hsum'] at this
    have hgt : Nat.findGreatest P (n*n) < energy (x ::ₘ y ::ₘ t) := by
      rw [← hMax]
      simp only [energy_cons]
      have := gain hx' he
      omega
    apply Nat.findGreatest_is_greatest hgt he'
    refine ⟨_, ⟨?_, by simpa only [Multiset.card_cons], hsum'⟩, hxy, rfl⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hx
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hy
    exact hIn z (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz))
  have hd : (v.filter (· ≠ 0)).Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro a
    rw [Multiset.count_filter]
    split
    · exact hsmall _ ‹_›
    · exact Nat.zero_le _
  refine ⟨⟨v.filter (· ≠ 0), hd⟩, ?_, (Multiset.card_le_card
    (Multiset.filter_le _ v)).trans hCard, ?_⟩
  · intro a ha
    obtain ⟨ha', ha0⟩ := Multiset.mem_filter.mp (show a ∈ v.filter (· ≠ 0) from ha)
    exact (Set.mem_insert_iff.mp (hIn a ha')).resolve_left ha0
  · change ((v.filter (· ≠ 0)).map id).sum = n
    rw [Multiset.map_id]
    have hz := Multiset.sum_filter_add_sum_filter_not (s := v) (· ≠ 0)
    rw [Multiset.sum_eq_zero (s := v.filter (fun a => ¬a ≠ 0)) (fun a ha =>
      not_not.mp (Multiset.mem_filter.mp ha).2), add_zero] at hz
    exact hz.trans hSum

end Erdos338
