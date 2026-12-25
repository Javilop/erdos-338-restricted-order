import Bands

noncomputable section
namespace Erdos338.Rank

open Filter

theorem large_hole {b : ℕ → ℕ} (h : legal b) {n N : ℕ} (hn : left N ≤ n)
    (hx : n ∉ toSet (bits b)) :
    ∃ s ≥ N, left s ≤ n ∧ n ≤ target s (b s) := by
  rw [member] at hx
  push Not at hx
  obtain ⟨s,ht,hu⟩ := hx
  have he := gap_end (h s)
  have hl := large_left s
  rw [lower] at hu
  refine ⟨s,?_,by omega,ht⟩
  by_contra! hsmall
  have : left (s+1) ≤ left N := left_strict.monotone hsmall
  omega

theorem total_multiset {M : ℕ} {S : Multiset ℕ} (h : ∀ a ∈ S, a ≤ M) :
    S.sum ≤ S.card * M := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    have := h a (Multiset.mem_cons_self a S)
    have := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    omega

theorem forced_ord {b : ℕ → ℕ} (h : legal b) (s : ℕ)
    (S : Multiset ℕ) (hS : ∀ a ∈ S, a ∈ toSet (bits b))
    (hs : S.sum = target s (b s)) : ord (b s) ≤ S.card := by
  have he : ∀ a ∈ S, a ≤ lower s (b s) := by
    intro a ha
    apply member.mp (hS a ha) s
    exact (Multiset.le_sum_of_mem ha).trans hs.le
  by_contra! hlt
  have hc : S.card ≤ ord (b s)-1 := by omega
  have hbad := ((total_multiset he).trans (Nat.mul_le_mul_right _ hc)).trans_lt
    (ordinary_limit (h s))
  exact hbad.ne hs

theorem forced_sep {b : ℕ → ℕ} (h : legal b) (s : ℕ)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a ∈ toSet (bits b))
    (hs : ∑ a ∈ S, a = target s (b s)) : sep (b s) ≤ S.card := by
  have he : S.val.sum = target s (b s) := (Finset.sum_val S).trans hs
  have hcard : ord (b s) ≤ S.card := forced_ord h s S.val hS he
  by_contra! hlt
  have hdiff : sep (b s) ≠ ord (b s) := by omega
  have hc : S.card ≤ ord (b s) := by unfold sep ord at *; omega
  have hh : ∀ a ∈ S, a ≤ scale s := by
    intro a ha
    have hu := member.mp (hS a ha) s ((Multiset.le_sum_of_mem
      (show a ∈ S.val from ha)).trans he.le)
    simpa [lower, padding, hdiff] using hu
  have hi := large_left s
  have hb := h s
  have htr := tri_positive (b s)
  have hbad := sum_distinct_le_top S (ord (b s)) (scale s) hh hc (by unfold ord; omega)
  rw [hs,target] at hbad
  omega

theorem order_iff {b : ℕ → ℕ} (h : legal b) (k : ℕ) :
    HasOrder (toSet (bits b)) k ↔ ∀ᶠ s in atTop, ord (b s) ≤ k := by
  rw [HasOrder,eventually_atTop,eventually_atTop]
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro s hs
    have hg := (scale_index s).le.trans (scale_target s (b s))
    obtain ⟨S,hS,hc,he⟩ := hN _ (hs.trans hg)
    exact (forced_ord h s S hS he).trans hc
  rintro ⟨N,hN⟩
  refine ⟨left N,?_⟩
  intro n hn
  by_cases hx : n ∈ toSet (bits b)
  · have hk := hN N le_rfl
    refine ⟨{n},by simpa only [Multiset.mem_singleton, forall_eq] using hx,?_,by simp⟩
    simp only [Multiset.card_singleton]
    unfold ord at hk
    omega
  obtain ⟨s,hs,hl,ht⟩ := large_hole h hn hx
  obtain ⟨S,hS,hc,he⟩ := local_ordinary h hl ht
  exact ⟨S,hS,hc.trans (hN s hs),he⟩

theorem restricted_iff {b : ℕ → ℕ} (h : legal b) (k : ℕ) :
    HasRestrictedOrder (toSet (bits b)) k ↔ ∀ᶠ s in atTop, sep (b s) ≤ k := by
  rw [HasRestrictedOrder,eventually_atTop,eventually_atTop]
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,?_⟩
    intro s hs
    have hg := (scale_index s).le.trans (scale_target s (b s))
    obtain ⟨S,hS,hc,he⟩ := hN _ (hs.trans hg)
    exact (forced_sep h s S hS he).trans hc
  rintro ⟨N,hN⟩
  refine ⟨left N,?_⟩
  intro n hn
  by_cases hx : n ∈ toSet (bits b)
  · have hk := hN N le_rfl
    refine ⟨{n},by simpa only [Finset.mem_singleton, forall_eq] using hx,?_,by simp⟩
    simp only [Finset.card_singleton]
    unfold sep at hk
    omega
  obtain ⟨s,hs,hl,ht⟩ := large_hole h hn hx
  obtain ⟨S,hS,hc,he⟩ := local_restricted h hl ht
  exact ⟨S,hS,hc.trans (hN s hs),he⟩

end Erdos338.Rank
