import Equality
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Filter.Finite

/-!
Repairing the sums of different enlargements of one set.
A row can take any unmarked letter or its own specified fallback.
-/
namespace Erdos338
open Filter

def Hits (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ a ∈ s, a ∈ A) ∧ s.card ≤ h ∧ ∑ a ∈ s, a = n

def rowSum : List (Set ℕ) → Set ℕ
  | [] => {0}
  | V :: vs => {n | ∃ x ∈ V, ∃ m ∈ rowSum vs, x + m = n}

def free (A D : Set ℕ) := alphabet A \ D

def enlarge (U : Set ℕ) (l : List ℕ) : List (Set ℕ) :=
  l.map fun a => insert a U

theorem seed (U : Set ℕ) (l : List ℕ) :
    (l : Multiset ℕ).sum ∈ rowSum (enlarge U l) := by
  induction l with
  | nil => exact Set.mem_singleton_iff.mpr (by simp)
  | cons a l ih =>
    change (a ::ₘ (l : Multiset ℕ)).sum ∈
      rowSum (insert a U :: enlarge U l)
    exact ⟨a, Set.mem_insert _ _, _, ih, (Multiset.sum_cons _ _).symm⟩

theorem row_word (A D : Set ℕ) {l : List ℕ} {n : ℕ}
    (hal : ∀ a ∈ (l : Multiset ℕ), a ∈ alphabet A)
    (hn : n ∈ rowSum (enlarge (free A D) l)) :
    ∃ w : Multiset ℕ, Ordinary A l.length n w ∧
      ∀ a ∈ D, w.count a ≤ (l : Multiset ℕ).count a := by
  induction l generalizing n with
  | nil =>
    have : n = 0 := hn
    subst n
    exact ⟨0, by simp [Ordinary], fun _ _ => Nat.zero_le _⟩
  | cons a l ih =>
    change n ∈ rowSum (insert a (free A D) :: enlarge (free A D) l) at hn
    obtain ⟨x, hx, m, hm, rfl⟩ := hn
    obtain ⟨w, ⟨hw, hc, he⟩, hwc⟩ :=
      ih (fun b hb => hal b (Multiset.mem_cons_of_mem hb)) hm
    have xin : x ∈ alphabet A := by
      rcases Set.mem_insert_iff.mp hx with rfl | hh
      · exact hal x (by simp)
      · exact hh.1
    refine ⟨x ::ₘ w, ⟨?_, by simpa using hc, by simp [he]⟩, ?_⟩
    · intro b hb
      rcases Multiset.mem_cons.mp hb with rfl | hh
      · exact xin
      · exact hw _ hh
    · intro b hb
      change (x ::ₘ w).count b ≤ (a ::ₘ (l : Multiset ℕ)).count b
      rw [Multiset.count_cons, Multiset.count_cons]
      apply Nat.add_le_add (hwc b hb)
      rcases Set.mem_insert_iff.mp hx with rfl | hh
      · exact le_rfl
      · have : b ≠ x := fun h => hh.2 (h ▸ hb)
        simp [this]

/-- Every restricted seed yields a sumset of h dense rows inside the
restricted sumset if the unmarked alphabet is dense. -/
theorem rows_of_hit {A D : Set ℕ} {h t : ℕ} (hD : Stable A h D) (hz : 0 ∉ D)
    (ht : Hits A h t) :
    ∃ vs : List (Set ℕ), vs.length = h ∧ (∀ V ∈ vs, free A D ⊆ V) ∧
      t ∈ rowSum vs ∧ ∀ n ∈ rowSum vs, Hits A h n := by
  obtain ⟨s, ha, hc, he⟩ := ht
  let l := (pad h s.val).toList
  have lp : (l : Multiset ℕ) = pad h s.val := Multiset.coe_toList _
  have hw := pad_word (u := s.val) (fun a h => ha a h) hc
  have hl : l.length = h := by rw [← Multiset.coe_card, lp]; exact hw.2
  refine ⟨enlarge (free A D) l, by simpa [enlarge] using hl, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hV
    exact Set.subset_insert _ _
  · have hs := seed (free A D) l
    rw [lp, pad_sum, Finset.sum_val, show (s.sum id) = t from he] at hs
    exact hs
  · intro n hn
    obtain ⟨w, hword, hle⟩ :=
      row_word A D (l := l) (by rw [lp]; exact hw.1) hn
    rw [hl] at hword
    apply repair (hD n) hword
    intro a hh
    have h := hle a hh
    rw [lp] at h
    exact h.trans (le_of_not_gt (fun hm => pad_unmarked hz _ _ ⟨a, hh, hm⟩))

end Erdos338
