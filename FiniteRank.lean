import Difference

/-! Initial pieces of the difference hierarchy when the order is bounded. -/
noncomputable section
namespace Erdos338.Rank

open Filter

def firstEven (C : ℕ → Set Tape) (n : ℕ) : Set Tape :=
  {x | ∃ i, 2*i < n ∧ x ∈ C (2*i) ∧ (i = 0 ∨ x ∉ C (2*i-1))}

def boundedEqual (h : ℕ) : Set Tape := {x | HasOrder (toSet x) h ∧ x ∈ equalOrder}

theorem one_distinct {A : Set ℕ} (h : HasOrder A 1) : HasRestrictedOrder A 1 := by
  filter_upwards [h] with n hn
  obtain ⟨S,hS,hc,hs⟩ := hn
  rcases Nat.eq_zero_or_pos S.card with hz | hp
  · have he := Multiset.card_eq_zero.mp hz
    subst S
    exact ⟨∅,by simp,by simp,by simpa using hs⟩
  have he : S.card = 1 := by omega
  obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp he
  exact ⟨{a},by simpa using hS,by simp,by simpa using hs⟩

theorem bounded_iff (h : ℕ) (x : Tape) :
    x ∈ boundedEqual h ↔
      ∃ k < h, HasRestrictedOrder (toSet x) (k+1) ∧ ¬ HasOrder (toSet x) k := by
  constructor
  · rintro ⟨ho,he⟩
    obtain ⟨k,hr,hn⟩ := (equal_iff x).mp he
    exact ⟨k, Nat.lt_of_not_ge (fun hk => hn (hasOrder_mono hk ho)),hr,hn⟩
  rintro ⟨k,hk,hr,hn⟩
  exact ⟨hasOrder_mono hk (hasOrder_of_hasRestrictedOrder hr),
    (equal_iff x).mpr ⟨k,hr,hn⟩⟩

def short (i : ℕ) := chain (i+3)

theorem short_even (x : Tape) (i : ℕ) :
    x ∈ short (2*i) ↔ HasOrder (toSet x) (i+1) ∨ HasRestrictedOrder (toSet x) (i+2) := by
  unfold short chain
  rw [show (2*i+3)/2 = i+1 by omega, show (2*i+3+1)/2 = i+2 by omega]
  rfl

theorem short_odd (x : Tape) (i : ℕ) (hi : 0 < i) :
    x ∈ short (2*i-1) ↔ HasOrder (toSet x) (i+1) := by
  unfold short chain
  rw [show (2*i-1+3)/2 = i+1 by omega, show (2*i-1+3+1)/2 = i+1 by omega]
  exact ⟨fun h => Or.elim h id hasOrder_of_hasRestrictedOrder,Or.inl⟩

theorem first_at_zero (x : Tape) (h : ℕ) (hh : 2 ≤ h)
    (hr : HasRestrictedOrder (toSet x) 2) : x ∈ boundedEqual h := by
  rw [bounded_iff]
  by_cases ho : HasOrder (toSet x) 1
  · exact ⟨0,by omega,one_distinct ho,fun f => (Nat.lt_irrefl 0) (positive_order f)⟩
  exact ⟨1,by omega,hr,ho⟩

theorem first_short (h : ℕ) (hh : 2 ≤ h) :
    boundedEqual h = firstEven short (2*h-3) := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk,hr,ho⟩ := (bounded_iff h x).mp hx
    cases k with
    | zero =>
      exact ⟨0,by omega,(short_even x 0).mpr (Or.inl (hasOrder_of_hasRestrictedOrder hr)),
        Or.inl rfl⟩
    | succ i =>
      refine ⟨i,by omega,(short_even x i).mpr (Or.inr hr),?_⟩
      rcases Nat.eq_zero_or_pos i with hz | hp
      · exact Or.inl hz
      exact Or.inr fun hx' => ho ((short_odd x i hp).mp hx')
  rintro ⟨i,hi,hx,hprev⟩
  rw [short_even] at hx
  rcases Nat.eq_zero_or_pos i with hz | hp
  · subst i
    apply first_at_zero x h hh
    exact hx.elim (fun h1 => hasRestrictedOrder_mono (by decide : 1 ≤ 2) (one_distinct h1)) id
  have hn : ¬ HasOrder (toSet x) (i+1) := fun ho =>
    (hprev.resolve_left hp.ne') ((short_odd x i hp).mpr ho)
  exact (bounded_iff h x).mpr ⟨i+1,by omega,hx.resolve_left hn,hn⟩

theorem upper_finite (h : ℕ) (hh : 2 ≤ h) :
    ∃ C : ℕ → Set Tape, Monotone C ∧ (∀ j, Fsigma (C j)) ∧
      boundedEqual h = firstEven C (2*h-3) :=
  ⟨short, fun _ _ he => chain_mono (Nat.add_le_add_right he 3), fun _ => chain_F _,
    first_short h hh⟩

end Erdos338.Rank
