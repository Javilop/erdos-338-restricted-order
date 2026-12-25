import Column

/-! Synchronize countably many F-sigma tests by a single discrete height. -/
noncomputable section
namespace Erdos338.Rank

open Finset Filter

def fires (F : Pieces) (x : Tape) (s i : ℕ) :=
  cost F x i s < cost F x i (s+1) ∧ i < cost F x i (s+1)

def height (F : Pieces) (x : Tape) (s : ℕ) : ℕ :=
  (range s).sup fun i =>
    if cost F x i s < cost F x i (s+1) ∧ i < cost F x i (s+1) then i+1 else 0

theorem height_le (F : Pieces) (x : Tape) (s k : ℕ) :
    height F x s ≤ k ↔ ∀ i < s, fires F x s i → i < k := by
  rw [height, Finset.sup_le_iff]
  simp only [mem_range, fires]
  constructor
  · intro h i hi hf
    have hh := h i hi
    simp only [hf] at hh
    exact hh
  intro h i hi
  split
  · exact h i hi ‹_›
  exact Nat.zero_le _

theorem height_bound (F : Pieces) (x : Tape) (s : ℕ) : height F x s ≤ s :=
  (height_le F x s s).mpr (fun _ hi _ => hi)

theorem height_local (F : Pieces) {s : ℕ} {x y : Tape} (h : agree (s+1) x y) :
    height F x s = height F y s := by
  unfold height
  apply Finset.sup_congr rfl
  intro i _
  rw [cost_local F i (s+1) h, cost_local F i s (agree_initial h (by omega))]

theorem height_continuous (F : Pieces) : Continuous (height F) := by
  rw [continuous_pi_iff]
  exact fun s => continuous_of_agree _ (s+1) fun _ _ h => height_local F h

theorem constant_tail {f : ℕ → ℕ} (hm : Monotone f) (l : ℕ)
    (hb : ∀ s, f s ≤ l) : ∃ m, ∀ s ≥ m, f s = f (s+1) := by
  induction l with
  | zero =>
    exact ⟨0,fun s _ => by have := hb s; have := hb (s+1); omega⟩
  | succ l ih =>
    by_cases h : ∃ m, f m = l+1
    · obtain ⟨m,he⟩ := h
      refine ⟨m,?_⟩
      intro s hs
      have := hm hs
      have h' : f s ≤ f (s+1) := hm (Nat.le_succ s)
      have := hb (s+1)
      omega
    push Not at h
    exact ih fun s => by have := h s; have := hb s; omega

theorem eventual_height {F : Pieces} {x : Tape} {i : ℕ} (h : arrived F x i) :
    ∀ᶠ s in atTop, height F x s ≤ i := by
  obtain ⟨l,hl⟩ := uniform_tail h
  have he : ∃ m, ∀ j < l, ∀ s ≥ m, i ≤ j → cost F x j s = cost F x j (s+1) := by
    apply finite_uniform
    intro j _
    by_cases hij : i ≤ j
    · obtain ⟨m,hm⟩ := constant_tail (cost_mono F x j) l (hl j hij)
      exact ⟨m,fun s hs _ => hm s hs⟩
    exact ⟨0,fun _ _ hji => False.elim (hij hji)⟩
  obtain ⟨m,hm⟩ := he
  rw [eventually_atTop]
  refine ⟨m,?_⟩
  intro s hs
  rw [height_le]
  intro j _ hf
  by_contra! hji
  have hj : j < l := hf.2.trans_le (hl j hji (s+1))
  exact hf.1.ne (hm j hj s hs hji)

theorem height_test {F : Pieces} (hc : ∀ j l, IsClosed (F j l)) (x : Tape) (i : ℕ) :
    (∀ᶠ s in atTop, height F x s ≤ i) ↔ arrived F x i := by
  refine ⟨?_, eventual_height⟩
  intro ht
  rw [eventually_atTop] at ht
  obtain ⟨N,hN⟩ := ht
  by_contra h
  let L := N+i+1
  let m := max i (cost F x i L)
  have he : ∀ s, cost F x i s ≤ m := by
    intro s
    induction s with
    | zero =>
      exact (cost_mono F x i (Nat.zero_le L)).trans (le_max_right _ _)
    | succ s ih =>
      by_cases hs : s < L
      · exact (cost_mono F x i (Nat.succ_le_of_lt hs)).trans (le_max_right _ _)
      by_contra! hbig
      have hm : i ≤ m := le_max_left _ _
      have hfi : fires F x s i := ⟨ih.trans_lt hbig, hm.trans_lt hbig⟩
      have hs' : N+i+1 ≤ s := Nat.le_of_not_gt hs
      exact (Nat.lt_irrefl i) ((height_le F x s i).mp (hN s (by omega)) i (by omega) hfi)
  obtain ⟨s,hs⟩ := cost_grows hc h m
  exact (he s).not_gt hs

end Erdos338.Rank
