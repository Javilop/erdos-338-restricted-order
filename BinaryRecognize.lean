import BinaryBox

/-! Bound the coefficients before running the finite comparison. -/

namespace Erdos338.Binary
set_option autoImplicit false
variable {a b c : ℤ} {n : ℕ}

theorem first_bound (r : Reduced a b c) (mem : n ∈ values a b c) : a ≤ n := by
  obtain ⟨hn,x,y,e⟩ := mem
  by_cases hy : y = 0
  · subst y
    simp [value] at e
    have hx : x ≠ 0 := by
      intro hx
      simp [hx] at e
      omega
    exact e ▸ (le_mul_of_one_le_right r.1.le (square_one hx))
  have := height r x hy
  exact r.2.2.2.trans (this.trans e.le)

theorem second_bound (r : Reduced a b c) (ha : a ≤ 2)
    (mem : n ∈ values a b c) (hn : n = 3 ∨ n = 5 ∨ n = 10) : c ≤ 10 := by
  obtain ⟨_,x,y,e⟩ := mem
  by_cases hy : y = 0
  · subst y
    simp [value] at e
    have ap := r.1
    have l : x^2 ≤ 22 := by
      have nn : (n : ℤ) ≤ 10 := by omega
      nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (sq_nonneg x)]
    have t := coord l
    simp only [box, List.mem_cons, List.not_mem_nil] at t
    rcases t with h|h|h|h|h|h|h|h|h|h <;> first | contradiction | (subst x; norm_num at e; omega)
  have := height r x hy
  omega

theorem small_tests {l : List ℕ} (p : l ∈ rows) :
    (1 ∈ l ∨ 2 ∈ l) ∧ (3 ∈ l ∨ 5 ∈ l ∨ 10 ∈ l) := by
  simp only [rows,List.mem_cons,List.not_mem_nil] at p
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|p <;> first | contradiction | decide

theorem necessary (r : Reduced a b c) (p : initial (values a b c) 11 ∈ rows) :
    a ≤ 2 ∧ c ≤ 10 := by
  have t := small_tests p
  simp only [mem_initial] at t
  have ha : a ≤ 2 := by
    rcases t.1 with h|h
    · have := first_bound r h.2
      omega
    · exact first_bound r h.2
  refine ⟨ha,?_⟩
  rcases t.2 with h|h|h <;> exact second_bound r ha h.2 (by decide)

theorem recognize (r : Reduced a b c) :
    initial (values a b c) 11 ∈ rows ↔ (a,b,c) ∈ seven := by
  by_cases h : a ≤ 2 ∧ c ≤ 10
  · have ⟨_,_,_,_⟩ := r
    let i : Fin 2 := ⟨(a-1).toNat,by omega⟩
    let j : Fin 3 := ⟨b.toNat,by omega⟩
    let k : Fin 10 := ⟨(c-1).toNat,by omega⟩
    have e := finite_test i j k
    dsimp only at e
    rw [show (i.val : ℤ) + 1 = a by dsimp [i]; omega,
        show (j.val : ℤ) = b by dsimp [j]; omega,
        show (k.val : ℤ) + 1 = c by dsimp [k]; omega] at e
    rw [read_box r le_rfl]
    exact e r.2.2.1 r.2.2.2
  constructor
  · exact fun p => (h (necessary r p)).elim
  · intro p
    simp [seven] at p
    rcases p with p|p|p|p|p|p|p <;> obtain ⟨rfl,rfl,rfl⟩ := p <;> exact (h (by decide)).elim

end Erdos338.Binary
