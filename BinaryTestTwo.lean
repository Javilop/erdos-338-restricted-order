import BinarySeven
import BinaryTestFour

/-! Two unconditional branches, and a precise account of what remains. -/
namespace Erdos338.Binary
set_option autoImplicit false

theorem orders_two {a b c : ℤ} (h : (a,b,c) ∈ three) :
    (basisOrder (values a b c), restrictedOrder (values a b c)) = (2,2) := by
  simp only [three, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  · exact orders101
  · exact Seven.orders112
  · exact orders102

theorem classification_two (a b c : ℤ) (h : (a,b,c) ∈ three) :
    (basisOrder (values a b c), restrictedOrder (values a b c)) = table a b c := by
  rw [orders_two h]
  simp only [three, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> decide +kernel

theorem recognize_two {a b c : ℤ} (r : Reduced a b c) :
    (1 ∈ values a b c ∧ 2 ∈ values a b c) ↔ (a,b,c) ∈ three := by
  constructor
  · rintro ⟨h1,h2⟩
    have e : a = 1 := by have := first_bound r h1; have := r.1; omega
    subst a
    have h : c ≤ 2 := by
      obtain ⟨_,x,y,h⟩ := h2
      by_cases hy : y = 0
      · subst y
        simp [value] at h
        have l : -1 ≤ x := by nlinarith
        have u : x ≤ 1 := by nlinarith
        interval_cases x <;> norm_num at h
      · have := height r x hy
        omega
    have bh : b = 0 ∨ b = 1 := by obtain ⟨_,_,_,_⟩ := r; omega
    have ch : c = 1 ∨ c = 2 := by obtain ⟨_,_,_,_⟩ := r; omega
    rcases bh with rfl|rfl <;> rcases ch with rfl|rfl
    · decide +kernel
    · decide +kernel
    · have h' : 2 ∈ initial (values 1 1 1) 2 := mem_initial.mpr ⟨le_rfl,h2⟩
      rw [read_box r (by decide)] at h'
      exact False.elim ((by decide +kernel : 2 ∉ visible 1 1 1 2) h')
    · decide +kernel
  · intro h
    suffices he : 1 ∈ visible a b c 2 ∧ 2 ∈ visible a b c 2 by
      rw [← read_box r (by decide : 2 ≤ 11)] at he
      exact ⟨(mem_initial.mp he.1).2,(mem_initial.mp he.2).2⟩
    simp only [three, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;> decide +kernel

/-- Two membership queries suffice to certify this branch. -/
theorem testTwo_orders {V : Set ℕ} (f : Family V) (x : 1 ∈ V) (y : 2 ∈ V) :
    (basisOrder V, restrictedOrder V) = (2,2) := by
  obtain ⟨a,b,c,r,_,rfl⟩ := reduced_rep f
  exact orders_two ((recognize_two r).mp ⟨x,y⟩)

/-- The only rows still assumed here are the ones involving a 3. -/
def RowsWithThree : Prop :=
  ∀ a b c : ℤ, Reduced a b c → Primitive a b c →
    (a,b,c) ∉ three → ¬32 ∣ 4*a*c-b^2 →
      (basisOrder (values a b c), restrictedOrder (values a b c)) = table a b c

theorem classification_iff_rowsWithThree : Classification ↔ RowsWithThree := by
  refine ⟨fun h a b c r p _ _ => h a b c r p, ?_⟩
  intro h a b c r p
  by_cases e : (a,b,c) ∈ three
  · exact classification_two a b c e
  by_cases hd : 32 ∣ 4*a*c-b^2
  · exact classification_four a b c r p hd
  · exact h a b c r p e hd

theorem prefix_rowsWithThree (H : RowsWithThree) {V : Set ℕ} (f : Family V) :
    basisOrder V ≠ restrictedOrder V ↔ initial V 11 ∈ rows :=
  prefix_iff (classification_iff_rowsWithThree.mpr H) f

/-- Here the observed set supplies a positive certificate. No order table
    is used in the decision, even as a premise. -/
theorem two_or_four {V : Set ℕ} [DecidablePred (· ∈ V)] (f : Family V)
    (test : (1 ∈ V ∧ 2 ∈ V) ∨ TestFour V) :
    (basisOrder V, restrictedOrder V) =
      if 1 ∈ V ∧ 2 ∈ V then (2,2) else (4,4) := by
  split
  · next h => exact testTwo_orders f h.1 h.2
  · next h => exact testFour_orders f (test.resolve_left h)

end Erdos338.Binary
