import Promise

/-! Merging two opposite odd-entry codes into one chain covering the domain.
    An unbounded finite order is a different promise from a uniform finite bound. -/
noncomputable section
namespace Erdos338.Rank

def starts (C : ℕ → Set Tape) (x : Tape) (i : ℕ) :=
  x ∈ C i ∧ ∀ j < i, x ∉ C j

theorem start_exists {C : ℕ → Set Tape} {x : Tape} (h : ∃ n, x ∈ C n) :
    ∃ i, starts C x i := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hj => Nat.find_min h hj⟩

theorem start_parity {C : ℕ → Set Tape} {x : Tape} {i : ℕ}
    (hm : Monotone C) (h : starts C x i) :
    x ∈ firstOdd C ↔ i % 2 = 1 := by
  constructor
  · rintro ⟨j,hj,hj'⟩
    have hu : i ≤ 2*j+1 := Nat.le_of_not_gt (fun hl => h.2 _ hl hj)
    have hl : 2*j < i := Nat.lt_of_not_ge (fun hle => hj' (hm hle h.1))
    omega
  intro hi
  refine ⟨i/2,?_,h.2 _ (by omega)⟩
  rw [show 2*(i/2)+1 = i by omega]
  exact h.1

theorem union_F {A B : Set Tape} (ha : Fsigma A) (hb : Fsigma B) : Fsigma (A ∪ B) := by
  obtain ⟨F,hF,h⟩ := ha
  obtain ⟨G,hG,g⟩ := hb
  refine ⟨fun i => F i ∪ G i,fun i => (hF i).union (hG i),?_⟩
  intro x
  rw [Set.mem_union,h,g]
  constructor
  · rintro (⟨t,ht⟩|⟨t,ht⟩)
    · exact ⟨t,Or.inl ht⟩
    exact ⟨t,Or.inr ht⟩
  rintro ⟨t,ht|ht⟩
  · exact Or.inl ⟨t,ht⟩
  exact Or.inr ⟨t,ht⟩

def lag (C : ℕ → Set Tape) : ℕ → Set Tape
  | 0 => ∅
  | n+1 => C n

theorem lag_mono {C : ℕ → Set Tape} (hm : Monotone C) : Monotone (lag C) := by
  intro i j hij
  cases i with
  | zero => exact Set.empty_subset _
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact hm (Nat.le_of_succ_le_succ hij)

theorem lag_F {C : ℕ → Set Tape} (hf : ∀ i, Fsigma (C i)) (j : ℕ) : Fsigma (lag C j) := by
  cases j with
  | zero => exact ⟨fun _ => ∅,fun _ => isClosed_empty,fun _ => by simp [lag]⟩
  | succ j => exact hf j

theorem lag_flip {C : ℕ → Set Tape} (hm : Monotone C) {x : Tape}
    (h : ∃ j, x ∈ C j) : x ∈ firstOdd (lag C) ↔ x ∉ firstOdd C := by
  obtain ⟨j,hj⟩ := start_exists h
  have he : starts (lag C) x (j+1) := by
    refine ⟨hj.1,?_⟩
    rintro (_|i) hi
    · simp [lag]
    exact hj.2 i (by omega)
  rw [start_parity (lag_mono hm) he,start_parity hm hj]
  omega

/-- The order in blocks of four is C(2i), D(2i), D(2i+1), C(2i+1).
    Each new piece is added to the union of all earlier pieces. -/
def interlace (C D : ℕ → Set Tape) (n : ℕ) :=
  C (n/4 + (n+1)/4) ∪ lag D ((n+2)/4 + (n+3)/4)

theorem interlace_mono {C D : ℕ → Set Tape} (hc : Monotone C) (hd : Monotone D) :
    Monotone (interlace C D) := by
  intro a b hab
  unfold interlace
  exact Set.union_subset_union (hc (by omega)) (lag_mono hd (by omega))

theorem interlace_F {C D : ℕ → Set Tape} (hc : ∀ i, Fsigma (C i))
    (hd : ∀ i, Fsigma (D i)) (n : ℕ) : Fsigma (interlace C D n) :=
  union_F (hc _) (lag_F hd _)

def posC (i : ℕ) := 2*i + i%2
def posD (i : ℕ) := 2*i + (i+1)%2

theorem start_interlace {C D : ℕ → Set Tape} {x : Tape} {n : ℕ}
    (h : starts (interlace C D) x n) :
    (∃ i, starts C x i ∧ n = posC i) ∨ (∃ i, starts D x i ∧ n = posD i) := by
  have ha : ∀ j, x ∈ C j → n ≤ posC j := by
    intro j hj
    by_contra! hlt
    apply h.2 _ hlt
    left
    rwa [show posC j / 4 + (posC j+1)/4 = j by
      unfold posC
      have hv : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
      rcases hv with hv|hv <;> omega]
  have hb : ∀ j, x ∈ D j → n ≤ posD j := by
    intro j hj
    by_contra! hlt
    apply h.2 _ hlt
    right
    rw [show (posD j+2)/4 + (posD j+3)/4 = j+1 by
      unfold posD
      have hv : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
      rcases hv with hv|hv <;> omega]
    exact hj
  rcases h.1 with hC | hD
  · let i := n/4 + (n+1)/4
    have hi := ha i hC
    have he : n = posC i := by unfold posC i at *; omega
    left
    refine ⟨i,⟨hC,?_⟩,he⟩
    intro j hj hh
    have := ha j hh
    unfold posC at *
    omega
  generalize he : (n+2)/4 + (n+3)/4 = l at hD
  cases l with
  | zero => exact False.elim hD
  | succ i =>
    have hi := hb i hD
    have hp : n = posD i := by unfold posD at *; omega
    right
    refine ⟨i,⟨hD,?_⟩,hp⟩
    intro j hj hh
    have := hb j hh
    unfold posD at *
    omega

theorem interlace_entry {C D : ℕ → Set Tape} (hc : Monotone C) (hd : Monotone D)
    (he : (firstOdd C)ᶜ = firstOdd D) (x : Tape) :
    (∃ n, x ∈ interlace C D n) ∧ (x ∈ firstOdd (interlace C D) ↔ x ∈ firstOdd C) := by
  have hex : ∃ n, x ∈ interlace C D n := by
    by_cases h : x ∈ firstOdd C
    · obtain ⟨j,hj,_⟩ := h
      exact ⟨4*(2*j+1),Or.inl (hc (by omega) hj)⟩
    have h' : x ∈ firstOdd D := he ▸ (show x ∈ (firstOdd C)ᶜ from h)
    obtain ⟨j,hj,_⟩ := h'
    refine ⟨4*(2*j+2),Or.inr ?_⟩
    rw [show (4*(2*j+2)+2)/4 + (4*(2*j+2)+3)/4 = 2*(2*j+2) by omega]
    exact lag_mono hd (by omega : 2*j+1+1 ≤ 2*(2*j+2)) hj
  refine ⟨hex,?_⟩
  obtain ⟨n,h⟩ := start_exists hex
  rw [start_parity (interlace_mono hc hd) h]
  rcases start_interlace h with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · rw [start_parity hc hi]
    unfold posC
    omega
  have hh : x ∉ firstOdd C ↔ i%2 = 1 := by
    rw [← start_parity hd hi, ← he]
    rfl
  change _ ↔ x ∈ firstOdd C
  unfold posD
  by_cases hx : x ∈ firstOdd C
  · have hh' : i%2 ≠ 1 := fun h' => (hh.mpr h') hx
    exact iff_of_true (by omega) hx
  have hh' := hh.mp hx
  exact iff_of_false (by omega) hx

end Erdos338.Rank
