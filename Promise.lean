import Simulate

/-! The exact relative difference rank under a restricted-order bound. -/
noncomputable section
namespace Erdos338.Rank

def dualEven (C : ℕ → Set Tape) (n : ℕ) : Set Tape :=
  {x | ¬ ∃ j, 2*j+1 < n ∧ x ∈ C (2*j+1) ∧ x ∉ C (2*j)}

theorem alternative_entry {C : ℕ → Set Tape} (hm : Monotone C)
    (n : ℕ) (hn : n % 2 = 0) {x : Tape} (hx : x ∈ C n) :
    x ∈ firstEven C (n+1) ↔ x ∈ dualEven C n := by
  classical
  constructor
  · rintro ⟨i,_,hi,hp⟩ ⟨j,_,hj,hq⟩
    by_cases h : i ≤ j
    · exact hq (hm (show 2*i ≤ 2*j by omega) hi)
    exact (hp.resolve_left (by omega)) (hm (show 2*j+1 ≤ 2*i-1 by omega) hj)
  intro hs
  have he : ∃ t, x ∈ C t := ⟨n,hx⟩
  let t := Nat.find he
  have ht : x ∈ C t := Nat.find_spec he
  have hl : t ≤ n := Nat.find_min' he hx
  have ho : t = 2*(t/2) := by
    by_contra hb
    have hu : 2*(t/2)+1 = t := by omega
    exact hs ⟨t/2, by omega, hu.symm ▸ ht,
      Nat.find_min he (show 2*(t/2) < t by omega)⟩
  refine ⟨t/2,by omega,?_,?_⟩
  · rwa [← ho]
  rcases Nat.eq_zero_or_pos (t/2) with hz | hp
  · exact Or.inl hz
  exact Or.inr (Nat.find_min he (show 2*(t/2)-1 < t by omega))

theorem dual_cap {C : ℕ → Set Tape} (n : ℕ) :
    dualEven (cap C n) n = dualEven C n := by
  ext x
  apply not_congr
  apply exists_congr
  intro i
  by_cases hi : 2*i+1 < n
  · simp [cap,hi,show 2*i < n by omega]
  simp [hi]

theorem upper_promise {h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℕ → Set Tape, Monotone C ∧ (∀ j, Fsigma (C j)) ∧ ∀ x,
      HasRestrictedOrder (toSet x) h → (x ∈ equalOrder ↔ x ∈ dualEven C (2*h-4)) := by
  have hm : Monotone short := fun _ _ he => chain_mono (Nat.add_le_add_right he 3)
  refine ⟨short,hm,fun _ => chain_F _,?_⟩
  intro x hr
  have he : x ∈ short (2*h-4) := by
    rw [show 2*h-4 = 2*(h-2) by omega, short_even, show h-2+2 = h by omega]
    exact Or.inr hr
  rw [← alternative_entry hm _ (by omega : (2*h-4)%2 = 0) he,
    show 2*h-4+1 = 2*h-3 by omega, ← first_short h hh]
  exact ⟨fun h' => ⟨hasOrder_of_hasRestrictedOrder hr,h'⟩,fun h' => h'.2⟩

theorem lower_promise {C : ℕ → Set Tape} (hm : Monotone C) (hf : ∀ i, Fsigma (C i))
    {h : ℕ} (hh : 2 ≤ h) :
    ∃ f : Tape → Tape, Continuous f ∧ dualEven C (2*h-4) = f ⁻¹' equalOrder ∧
      ∀ x, HasRestrictedOrder (toSet (f x)) h := by
  let n := 2*h-4
  have hD := cap_mono hm n
  obtain ⟨f,hc,he,hu⟩ := simulate_bounded hD (cap_F hf _) hh
  have hr : ∀ x, HasRestrictedOrder (toSet (f x)) h :=
    fun x => (hu x).2.1.mpr (by simp [cap,n])
  refine ⟨f,hc,?_,hr⟩
  ext x
  have hi : x ∈ cap C n n := by simp [cap]
  have hh' := alternative_entry hD n (by unfold n; omega) hi
  rw [dual_cap,show n+1 = 2*h-3 by unfold n; omega,he,Set.mem_preimage] at hh'
  rw [Set.mem_preimage, ← hh']
  exact ⟨fun h' => h'.2,fun h' => ⟨hasOrder_of_hasRestrictedOrder (hr x),h'⟩⟩

end Erdos338.Rank
