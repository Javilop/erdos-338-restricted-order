import LensMarks

/-! Each positive address has its own odd base-32 position. The common
even position may lie on either side of that private position. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens

def point (N i : ℕ) := 32^(2*(N+1)) + 32^(2*i+1)

theorem point_strict (N : ℕ) : StrictMono (point N) := by
  intro i j ij
  unfold point
  exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) (by omega)) _

theorem point_even (N i : ℕ) : point N i % 2 = 0 := by
  unfold point
  rw [show 2*(N+1) = 2*N+1+1 by omega, Nat.pow_succ 32 (2*N+1), Nat.pow_succ 32 (2*i)]
  omega

/- At position M, each of the w contributing powers below that
position adds at most M/32 to the remainder. -/
private def Chunk (M x c w : ℕ) : Prop :=
  ∃ r q : ℕ, 32*r ≤ w*M ∧ x = r + M*(c+32*q)

private theorem Chunk.add {M x y c d i j : ℕ}
    (a : Chunk M x c i) (b : Chunk M y d j) :
    Chunk M (x+y) (c+d) (i+j) := by
  obtain ⟨r,q,hx,ex⟩ := a
  obtain ⟨s,t,hy,ey⟩ := b
  refine ⟨r+s,q+t,?_,?_⟩
  · rw [Nat.add_mul]
    omega
  · have middle : c+d+32*(q+t) = (c+32*q)+(d+32*t) := by omega
    rw [middle,Nat.mul_add M (c+32*q)]
    omega

private theorem Chunk.read {M x c w : ℕ} (a : Chunk M x c w)
    (pm : 0 < M) (hw : w ≤ 12) (hc : c ≤ 6) : x / M % 32 = c := by
  obtain ⟨r,q,hr,rfl⟩ := a
  have h := Nat.mul_le_mul_right M hw
  have small : r < M := by omega
  rw [Nat.add_mul_div_left _ _ pm, Nat.div_eq_of_lt small, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem one_power (i j : ℕ) :
    Chunk (32^j) (32^i) (if i=j then 1 else 0) 1 := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · refine ⟨32^i,0,?_,?_⟩
    · have step : 32^(i+1) ≤ 32^j := Nat.pow_le_pow_right (by decide) h
      rw [Nat.pow_succ] at step
      omega
    · simp [Nat.ne_of_lt h]
  · subst i
    exact ⟨0,0,by omega,by simp⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i by omega)
    refine ⟨0,32^k,by omega,?_⟩
    rw [ite_eq_right (by omega),hk,Nat.pow_add,Nat.pow_succ]
    simp only [Nat.zero_add,Nat.mul_assoc]

variable {P : ℕ → Prop} {N : ℕ}

private theorem single_digit (h : ∀ p, P p → ∃ i, p = point N i)
    (j : ℕ) {p : ℕ} (hp : label P p) :
    Chunk (32^(2*j+1)) p (if point N j = p then 1 else 0) 2 := by
  rcases hp with rfl | hp
  · have pos : 0 < point N j :=
      Nat.add_pos_left (Nat.pow_pos (by decide)) _
    exact ⟨0,0,by omega,by simp [pos.ne']⟩
  · obtain ⟨i,rfl⟩ := h p hp
    have a := one_power (2*(N+1)) (2*j+1)
    have b := one_power (2*i+1) (2*j+1)
    rw [ite_eq_right (by omega)] at a
    have eq : 2*i+1 = 2*j+1 ↔ point N j = point N i := by
      rw [(point_strict N).injective.eq_iff]
      omega
    simp only [eq] at b
    have total := a.add b
    rw [Nat.zero_add] at total
    exact total

private theorem sum_digit (h : ∀ p, P p → ∃ i, p = point N i)
    (j : ℕ) (U : Multiset ℕ) (hu : ∀ p ∈ U, label P p) :
    Chunk (32^(2*j+1)) U.sum (U.count (point N j)) (2*U.card) := by
  induction U using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp⟩
  | cons p U ih =>
    have a := single_digit h j (hu p (Multiset.mem_cons_self _ _))
    have b := ih (fun q hq => hu q (Multiset.mem_cons_of_mem hq))
    rw [Multiset.sum_cons, Multiset.count_cons, Multiset.card_cons,
      Nat.add_comm (U.count _), Nat.mul_add, Nat.mul_one, Nat.add_comm (2*U.card)]
    exact a.add b

/-- In a six-term sum there are at most twelve powers. No carry
reaches a private digit. Equal cardinalities recover the zero count. -/
theorem digit_six (h : ∀ p, P p → ∃ i, p = point N i) : uniqueSix P := by
  intro U V cu cv hu hv eq
  have same (p : ℕ) (nz : p ≠ 0) : U.count p = V.count p := by
    by_cases hp : P p
    · obtain ⟨j,rfl⟩ := h p hp
      have a := (sum_digit h j U hu).read (Nat.pow_pos (by decide)) (by omega)
        ((Multiset.count_le_card _ _).trans cu.le)
      have b := (sum_digit h j V hv).read (Nat.pow_pos (by decide)) (by omega)
        ((Multiset.count_le_card _ _).trans cv.le)
      rw [← a, ← b, eq]
    · rw [Multiset.count_eq_zero.mpr (fun hm => hp ((hu p hm).resolve_left nz)),
        Multiset.count_eq_zero.mpr (fun hm => hp ((hv p hm).resolve_left nz))]
  rcases Nat.le_total (U.count 0) (V.count 0) with le | le
  · refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr ?_) (by omega)
    intro p
    by_cases zero : p = 0
    · exact zero.symm ▸ le
    · exact (same p zero).le
  · symm
    refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr ?_) (by omega)
    intro p
    by_cases zero : p = 0
    · exact zero.symm ▸ le
    · exact (same p zero).ge

end Erdos338.Four.Lens
