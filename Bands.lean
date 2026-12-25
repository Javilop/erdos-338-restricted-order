import GapScale

noncomputable section
namespace Erdos338.Rank

open scoped Classical

def legal (b : ℕ → ℕ) := ∀ s, b s ≤ s+1

def bits (b : ℕ → ℕ) (n : ℕ) : Bool :=
  if ∀ s < n, n ≤ target s (b s) → n ≤ lower s (b s) then true else false

theorem member {b : ℕ → ℕ} {n : ℕ} : n ∈ toSet (bits b) ↔
    ∀ s, n ≤ target s (b s) → n ≤ lower s (b s) := by
  simp only [toSet, bits, Set.mem_ofPred_eq, ite_eq_left_iff, Bool.false_eq_true, imp_false,
    not_not]
  constructor
  · intro hn s hs
    by_cases h : s < n
    · exact hn s h hs
    have := scale_index s
    unfold lower
    omega
  exact fun hn s _ => hn s

theorem bits_continuous (w : Tape → ℕ → ℕ)
    (hl : ∀ s x y, agree (s+1) x y → w x s = w y s) :
    Continuous (fun x => bits (w x)) := by
  rw [continuous_pi_iff]
  intro n
  apply continuous_of_agree _ n
  intro x y he
  unfold bits
  congr 1
  apply propext
  constructor
  · intro h s hs
    rw [← hl s x y (agree_initial he hs)]
    exact h s hs
  intro h s hs
  rw [hl s x y (agree_initial he hs)]
  exact h s hs

theorem solid {b : ℕ → ℕ} (h : legal b) {s n : ℕ}
    (hl : left s ≤ n) (hu : n ≤ lower s (b s)) : n ∈ toSet (bits b) := by
  rw [member]
  intro j hj
  rcases lt_trichotomy j s with hlt | heq | hgt
  · have := (gap_end (h j)).trans_le (left_strict.monotone hlt)
    omega
  · exact heq.symm ▸ hu
  have hh := gap_end (h s)
  have he := ordinary_limit (h s)
  have hpos : 0 < ord (b s) - 1 := by unfold ord; omega
  have hi := Nat.le_mul_of_pos_left (lower s (b s)) hpos
  have hsj : left (s+1) ≤ left j := left_strict.monotone hgt
  have hg := large_left j
  rw [lower]
  omega

theorem local_ordinary {b : ℕ → ℕ} (h : legal b) {s n : ℕ}
    (hl : left s ≤ n) (ht : n ≤ target s (b s)) :
    ∃ S : Multiset ℕ, (∀ a ∈ S, a ∈ toSet (bits b)) ∧ S.card ≤ ord (b s) ∧ S.sum = n := by
  by_cases hu : n ≤ lower s (b s)
  · refine ⟨{n}, ?_, ?_, by simp⟩
    · simpa only [Multiset.mem_singleton, forall_eq] using solid h hl hu
    · simp [ord]
  have hc : ord (b s) ≤ sep (b s) := by unfold ord sep; omega
  have ha := Nat.mul_le_mul_right (left s) hc
  have hh := gap_small (h s)
  have hlg := large_left s
  have hn : scale s ≤ n := by unfold lower at hu; omega
  obtain ⟨S,hS,hc',hs⟩ := interval_ord_sumset
    (show left s ≤ scale s by omega) (ord (b s)) (by unfold ord; omega) n (by omega) ht
  exact ⟨S, fun a ha => solid h (hS a ha).1 ((hS a ha).2.trans (Nat.le_add_right _ _)),
    hc'.le, hs⟩

theorem local_restricted {b : ℕ → ℕ} (h : legal b) {s n : ℕ}
    (hl : left s ≤ n) (ht : n ≤ target s (b s)) :
    ∃ S : Finset ℕ, (∀ a ∈ S, a ∈ toSet (bits b)) ∧ S.card ≤ sep (b s) ∧ ∑ a ∈ S, a = n := by
  by_cases hu : n ≤ lower s (b s)
  · refine ⟨{n}, ?_, ?_, by simp⟩
    · simpa only [Finset.mem_singleton, forall_eq] using solid h hl hu
    · simp [sep]
  have hc : sep (b s) ≤ s+5 := by have := h s; unfold sep; omega
  have hn : scale s ≤ n := by unfold lower at hu; omega
  have hlg := large_left s
  have ht' := (Nat.add_le_add_right ht (triC (sep (b s)))).trans (distinct_limit (h s))
  obtain ⟨S,hS,hc',hs⟩ := interval_res_sumset (sep (b s)) (left s) (lower s (b s)) n
    (by unfold lower; omega) ((gap_small (h s)).trans hn) ht'
  exact ⟨S,fun a ha => solid h (hS a ha).1 (hS a ha).2,hc'.le,hs⟩

end Erdos338.Rank
