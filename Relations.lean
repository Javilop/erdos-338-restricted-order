import Progressions

/-!
The progression closure on the whole basis and the ordinary additive-relation test.
All words have h entries, including any needed zero padding.
-/

open Filter
namespace Erdos338

/-- Global closure. There is no prescribed target or weight limit. -/
def Stable (A : Set ℕ) (h : ℕ) (D : Set ℕ) : Prop := ∀ n, ClosedAt A h n D

def locked (A : Set ℕ) (h : ℕ) : Set ℕ := {a | ∀ D, Stable A h D → a ∈ D}

theorem locked_le {A D : Set ℕ} {h : ℕ} (hD : Stable A h D) :
    locked A h ⊆ D := fun _ ha => ha D hD

theorem locked_stable (A : Set ℕ) (h : ℕ) : Stable A h (locked A h) := by
  intro n a ha hp t hc hs ht D hD
  apply hD n a ha hp t hc hs
  intro x y he
  rcases ht x y he with ⟨hx, hx'⟩ | ⟨hy, hy'⟩
  · exact .inl ⟨hx D hD, hx'⟩
  · exact .inr ⟨hy D hD, hy'⟩

theorem core_le_locked (A : Set ℕ) (h n : ℕ) : core A h n ⊆ locked A h :=
  core_le (locked_stable A h n)

def Low (A : Set ℕ) (h : ℕ) : Set ℕ :=
  {a | a ∈ A ∧ 0 < a ∧ ∃ s : Finset ℕ, s.card + 2 ≤ h ∧
    ∀ x y, properPair A a x y → x ∈ s}

/-- Distinct proper pairs have different left endpoints and do not share vertices. -/
theorem low_stable (A : Set ℕ) (h : ℕ) : Stable A h (Low A h) := by
  intro n a ha hp t hc _ ht
  let left (u : ℕ) := if u < a then u else (a+a)-u
  refine ⟨ha, hp, t.toFinset.image left, ?_, ?_⟩
  · have hh := Finset.card_image_le (s := t.toFinset) (f := left)
    have h' := Multiset.toFinset_card_le t
    omega
  · intro x y he
    have hx := he.2.2.1
    have hy := he.2.2.2.1
    have heq := he.2.2.2.2
    rcases ht x y he with ⟨_, hx'⟩ | ⟨_, hy'⟩
    · exact Finset.mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr hx', ite_eq_left hx⟩
    · refine Finset.mem_image.mpr ⟨y, Multiset.mem_toFinset.mpr hy', ?_⟩
      simp only [left, ite_eq_right (not_lt.mpr hy.le)]
      omega

theorem locked_low (A : Set ℕ) (h : ℕ) : locked A h ⊆ Low A h :=
  locked_le (low_stable A h)

def Word (A : Set ℕ) (h : ℕ) (u : Multiset ℕ) : Prop :=
  (∀ a ∈ u, a ∈ alphabet A) ∧ u.card = h

def Mark (D : Set ℕ) (u : Multiset ℕ) : Prop := ∃ a ∈ D, 1 < u.count a

/-- The directed edge boundary has size at least |X| minus an absolute constant.
    All endpoints are ordinary words. No positivity test at individual target
    integers is used in this definition. -/
def Expansion (A : Set ℕ) (h : ℕ) (D : Set ℕ) : Prop :=
  ∃ K : ℕ, ∀ X : Finset (Multiset ℕ), (∀ u ∈ X, Word A h u ∧ Mark D u) →
    ∃ E : Finset (Multiset ℕ × Multiset ℕ), X.card ≤ E.card + K ∧
      ∀ e ∈ E, e.1 ∈ X ∧ Word A h e.2 ∧ e.1.sum = e.2.sum ∧ e.2 ∉ X

/-- A finite universe containing every word of weight at most N. -/
def box (h N : ℕ) : Finset (Multiset ℕ) :=
  (h • (Finset.range (N+1)).val).powerset.toFinset

theorem mem_box {u : Multiset ℕ} {N h : ℕ} (hc : u.card ≤ h) (hs : u.sum ≤ N) :
    u ∈ box h N := by
  apply Multiset.mem_toFinset.mpr
  apply Multiset.mem_powerset.mpr
  apply Multiset.le_iff_count.mpr
  intro a
  by_cases ha : a ∈ u
  · have hh := hs
    rw [← Multiset.cons_erase ha, Multiset.sum_cons] at hh
    have hin : a ∈ (Finset.range (N+1)).val := by
      rw [Finset.mem_val, Finset.mem_range]
      omega
    rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem (Finset.range (N+1)).nodup hin,
      mul_one]
    exact (Multiset.count_le_card a u).trans hc
  · simp [Multiset.count_eq_zero.mpr ha]

/-- Pad an ordinary representation. An entry of D is always positive. -/
def pad (h : ℕ) (u : Multiset ℕ) := u + Multiset.replicate (h-u.card) 0

theorem pad_word {A : Set ℕ} {h : ℕ} {u : Multiset ℕ} (hu : ∀ a ∈ u, a ∈ A)
    (hc : u.card ≤ h) : Word A h (pad h u) := by
  refine ⟨?_, by simp [pad, Nat.add_sub_of_le hc]⟩
  intro a ha
  rcases Multiset.mem_add.mp ha with h | h
  · exact Set.mem_insert_of_mem _ (hu a h)
  · exact Set.mem_insert_iff.mpr (.inl (Multiset.eq_of_mem_replicate h))

@[simp] theorem pad_sum (h : ℕ) (u : Multiset ℕ) : (pad h u).sum = u.sum := by
  simp [pad]

theorem pad_unmarked {D : Set ℕ} (hD : 0 ∉ D) (h : ℕ) (s : Finset ℕ) :
    ¬Mark D (pad h s.val) := by
  rintro ⟨a, ha, hl⟩
  have hn : (0 : ℕ) ≠ a := by rintro rfl; exact hD ha
  simp only [pad, Multiset.count_add, Multiset.count_replicate, ite_eq_right hn, add_zero] at hl
  exact (not_lt.mpr (Multiset.nodup_iff_count_le_one.mp s.nodup a)) hl

end Erdos338
