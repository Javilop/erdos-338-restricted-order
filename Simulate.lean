import FiniteRank

/-! A chain simulator for the odd finite differences and their even duals. -/
noncomputable section
namespace Erdos338.Rank

open Filter

def evenTape (F : Pieces) (x : Tape) := bits (height F x)

theorem legal_even (F : Pieces) (x : Tape) : legal (height F x) :=
  fun i => (height_bound F x i).trans (Nat.le_succ i)

theorem all_budgets {C : ℕ → Set Tape} (hm : Monotone C) (hf : ∀ i, Fsigma (C i)) :
    ∃ f : Tape → Tape, Continuous f ∧ ∀ x, ¬ HasOrder (toSet (f x)) 1 ∧
      ∀ i, (HasOrder (toSet (f x)) (i+2) ↔ x ∈ C (2*i+1)) ∧
        (HasRestrictedOrder (toSet (f x)) (i+2) ↔ x ∈ C (2*i)) := by
  unfold Fsigma at hf
  choose F hc he using hf
  refine ⟨evenTape F, bits_continuous (height F) (fun _ _ _ h => height_local F h), ?_⟩
  intro x
  constructor
  · intro h
    rw [evenTape, order_iff (legal_even F x)] at h
    obtain ⟨j,hj⟩ := h.exists
    unfold ord at hj
    omega
  intro i
  constructor
  · rw [evenTape, order_iff (legal_even F x), ← pieces_match hm he, ← height_test hc]
    apply Filter.eventually_congr
    exact Eventually.of_forall fun s => by unfold ord; omega
  rw [evenTape, restricted_iff (legal_even F x), ← pieces_match hm he, ← height_test hc]
  apply Filter.eventually_congr
  exact Eventually.of_forall fun s => by unfold sep; omega

theorem simulate_bounded {C : ℕ → Set Tape} (hm : Monotone C) (hf : ∀ i, Fsigma (C i))
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ f : Tape → Tape, Continuous f ∧ firstEven C (2*h-3) = f ⁻¹' boundedEqual h ∧
      ∀ x, (HasOrder (toSet (f x)) h ↔ x ∈ C (2*h-3)) ∧
        (HasRestrictedOrder (toSet (f x)) h ↔ x ∈ C (2*h-4)) ∧
        (HasRestrictedOrder (toSet (f x)) (h+1) ↔ x ∈ C (2*h-2)) := by
  obtain ⟨f,hc,hf'⟩ := all_budgets hm hf
  refine ⟨f,hc,?_,?_⟩
  · ext x
    rw [Set.mem_preimage, bounded_iff]
    obtain ⟨ho,ha⟩ := hf' x
    have hpre : ∀ i : ℕ, ¬ HasOrder (toSet (f x)) (i+1) ↔
        i = 0 ∨ x ∉ C (2*i-1) := by
      intro i
      cases i with
      | zero => simp [ho]
      | succ j =>
        rw [show 2*(j+1)-1 = 2*j+1 by omega, ← (ha j).1]
        simp
    constructor
    · rintro ⟨i,hi,he,hp⟩
      exact ⟨i+1,by omega,(ha i).2.mpr he,(hpre i).mpr hp⟩
    rintro ⟨k,hk,hr,hn⟩
    cases k with
    | zero => exact False.elim (ho (hasOrder_of_hasRestrictedOrder hr))
    | succ i =>
      exact ⟨i,by omega,(ha i).2.mp hr,(hpre i).mp hn⟩
  intro x
  have he := (hf' x).2 (h-2)
  rw [show h-2+2 = h by omega, show 2*(h-2)+1 = 2*h-3 by omega,
    show 2*(h-2) = 2*h-4 by omega] at he
  have hs := ((hf' x).2 (h-1)).2
  rw [show h-1+2 = h+1 by omega, show 2*(h-1) = 2*h-2 by omega] at hs
  exact ⟨he.1,he.2,hs⟩

def cap (C : ℕ → Set Tape) (n i : ℕ) := if i < n then C i else Set.univ

theorem cap_mono {C : ℕ → Set Tape} (hm : Monotone C) (n : ℕ) : Monotone (cap C n) := by
  intro i j hij
  by_cases hj : j < n
  · simp only [cap,hij.trans_lt hj,hj,↓reduceIte]
    exact hm hij
  simp [cap,hj]

theorem cap_F {C : ℕ → Set Tape} (hf : ∀ i, Fsigma (C i)) (n i : ℕ) :
    Fsigma (cap C n i) := by
  unfold cap
  split
  · exact hf i
  exact ⟨fun _ => Set.univ,fun _ => isClosed_univ,fun _ => by simp⟩

theorem first_cap {C : ℕ → Set Tape} {n N : ℕ} (hn : n ≤ N) :
    firstEven (cap C N) n = firstEven C n := by
  ext x
  constructor
  · rintro ⟨i,hi,he,hp⟩
    simp only [cap, show 2*i < N by omega, show 2*i-1 < N by omega, ↓reduceIte] at he hp
    exact ⟨i,hi,he,hp⟩
  rintro ⟨i,hi,he,hp⟩
  refine ⟨i,hi,?_,?_⟩
  · simpa only [cap,show 2*i < N by omega,↓reduceIte] using he
  simpa only [cap,show 2*i-1 < N by omega,↓reduceIte] using hp

theorem lower_finite {C : ℕ → Set Tape} (hm : Monotone C) (hf : ∀ i, Fsigma (C i))
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ f : Tape → Tape, Continuous f ∧ firstEven C (2*h-3) = f ⁻¹' boundedEqual h ∧
      ∀ x, HasOrder (toSet (f x)) h ∧ HasRestrictedOrder (toSet (f x)) (h+1) := by
  obtain ⟨f,hc,he,hu⟩ := simulate_bounded (cap_mono hm (2*h-3)) (cap_F hf _) hh
  rw [first_cap le_rfl] at he
  exact ⟨f,hc,he,fun x => ⟨(hu x).1.mpr (by simp [cap]),
    (hu x).2.2.mpr (by simp [cap,show ¬ 2*h-2 < 2*h-3 by omega])⟩⟩

end Erdos338.Rank
