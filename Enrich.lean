import FiniteTest

/-!
A finite family of exceptional elements is enough to get either ambient
density or eventual periodicity. The only analytic assumption in these
results is the ordinary multiset version of Kneser's density theorem
(with one summand set per slot). No positivity condition on h*d - 1.
-/
namespace Erdos338
open Filter

/-- Kneser for h not necessarily equal summands with a common lower bound.
For g ≥ 1 the periodic alternative gives a density loss at most (h-1)/g. -/
def MultiKneser : Prop :=
  ∀ (vs : List (Set ℕ)) (d : ℝ), 2 ≤ vs.length → 0 < d →
    (∀ V ∈ vs, 0 ∈ V ∧ Lower V d) →
    Lower (rowSum vs) ((vs.length : ℝ)*d) ∨
    ∃ g : ℕ, 0 < g ∧
      Lower (rowSum vs) ((vs.length : ℝ)*d - (vs.length - 1 : ℝ)/g) ∧
      (∀ t ∈ rowSum vs, ∀ᶠ n in atTop, n % g = t % g → n ∈ rowSum vs)

theorem lowbound_mono {A : Set ℕ} {a b : ℝ} (hb : Lower A b) (ha : a ≤ b) :
    Lower A a := by
  intro ε he
  filter_upwards [hb ε he] with n hn
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right ha ε) (Nat.cast_nonneg _)) hn

noncomputable def cutoffLoss (h : ℕ) (ε : ℝ) : ℕ := ⌊((h:ℝ)-1)/ε⌋₊

/-- A fixed finite family suffices to realize all possible small periods. -/
def mixed (A : Set ℕ) (h : ℕ) (W : Finset ℕ) : Set ℕ :=
  {n | ∃ l : List ℕ, l.length = h ∧
        (∀ x ∈ (l : Multiset ℕ), x ∈ alphabet (↑W : Set ℕ)) ∧
        Quotas (Low A h) (l : Multiset ℕ) ∧ n ∈ rowSum (enlarge (free A (Low A h)) l)}

theorem rows_in_mix {A : Set ℕ} {h : ℕ} {W : Finset ℕ}
    (hw : ∀ a ∈ W, a ∈ A) :
    mixed A h W ⊆ {n | Hits A h n} := by
  rintro n ⟨l, hl, hal, hq, hn⟩
  have ha : ∀ x ∈ (l : Multiset ℕ), x ∈ alphabet A := by
    intro x hx
    rcases Set.mem_insert_iff.mp (hal x hx) with rfl | hv
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hw _ hv)
  obtain ⟨w, ho, hc⟩ := row_word A (Low A h) ha hn
  rw [hl] at ho
  exact repair (low_stable A h n) ho (fun x hx => (hc x hx).trans (hq _ hx))

theorem enrich_hit {A : Set ℕ} {h t : ℕ} {W : Finset ℕ}
    (ht : Hits (↑W : Set ℕ) h t) :
    ∃ vs : List (Set ℕ), vs.length = h ∧ (∀ V ∈ vs, free A (Low A h) ⊆ V) ∧
      t ∈ rowSum vs ∧ rowSum vs ⊆ mixed A h W := by
  obtain ⟨s, ha, hc, he⟩ := ht
  let l := (pad h s.val).toList
  have lp : (l : Multiset ℕ) = pad h s.val := Multiset.coe_toList _
  have hw := pad_word (A:=(↑W : Set ℕ)) (u := s.val) (fun a h => ha a h) hc
  have hl : l.length = h := by rw [← Multiset.coe_card, lp]; exact hw.2
  refine ⟨enlarge (free A (Low A h)) l, by simpa [enlarge] using hl, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hV
    exact Set.subset_insert _ _
  · have hs := seed (free A (Low A h)) l
    rw [lp, pad_sum, Finset.sum_val, show (s.sum id) = t from he] at hs
    exact hs
  · intro n hn
    refine ⟨l, hl, by rw [lp]; exact hw.1, ?_, hn⟩
    rw [lp]
    exact fun a ha => le_of_not_gt (fun hm =>
      pad_unmarked (D:=Low A h) (fun h0 => (Nat.lt_irrefl 0) h0.2.1) _ _ ⟨a, ha, hm⟩)

end Erdos338
