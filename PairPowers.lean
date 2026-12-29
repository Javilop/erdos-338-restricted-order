import PairAlign

/-!
Two explicit sources of unbounded B₄ sets. In the second one every
point has an odd position of its own. Its even position may be shared
with arbitrarily many other points.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair

/-- Positive powers of 32, starting at 32. -/
def powers (n : ℕ) : Prop := ∃ i : ℕ, n = 32^(i+1)

/-- The point indexed by i has a private digit at position 2i+1.
The position of its other digit is given by the arbitrary function t. -/
def privatePowers (t : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ i : ℕ, n = 32^(2*t i) + 32^(2*i+1)

theorem powers_low : ∀ n, powers n → 3 ≤ n := by
  rintro _ ⟨i,rfl⟩
  have : 32^1 ≤ 32^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem powers_unbounded (N : ℕ) : ∃ n, powers n ∧ N < n := by
  refine ⟨32^(N+1),⟨N,rfl⟩,?_⟩
  have : N+1 < 32^(N+1) := Nat.lt_pow_self (by decide)
  omega

theorem privatePowers_low (t : ℕ → ℕ) : ∀ n, privatePowers t n → 3 ≤ n := by
  rintro _ ⟨i,rfl⟩
  have : 32^1 ≤ 32^(2*i+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ((show 3 ≤ 32^1 by decide).trans this).trans (Nat.le_add_left _ _)

theorem privatePowers_unbounded (t : ℕ → ℕ) (N : ℕ) :
    ∃ n, privatePowers t n ∧ N < n := by
  refine ⟨32^(2*t N) + 32^(2*N+1),⟨N,rfl⟩,?_⟩
  have : 2*N+1 < 32^(2*N+1) := Nat.lt_pow_self (by decide)
  exact ((show N < 2*N+1 by omega).trans this).trans_le (Nat.le_add_left _ _)

/-- At place M, c is the designated coefficient. The lower terms are
bounded by one thirty-second of M per contributing power. -/
private def Chunk (M x c width : ℕ) : Prop :=
  ∃ r q : ℕ, 32*r ≤ width*M ∧ x = r + M*(c+32*q)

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

private theorem Chunk.read {M x c i : ℕ} (a : Chunk M x c i)
    (pm : 0 < M) (hi : i ≤ 8) (hc : c ≤ 8) : x / M % 32 = c := by
  obtain ⟨r,q,hr,rfl⟩ := a
  have h := Nat.mul_le_mul_right M hi
  have small : r < M := by omega
  rw [Nat.add_mul_div_left _ _ pm, Nat.div_eq_of_lt small, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem onePower (i j : ℕ) :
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

/-- A private digit recognizes a member of the sequence. -/
private theorem digitInjective {v place : ℕ → ℕ}
    (one : ∀ i j, Chunk (32^(place j)) (v i) (if i=j then 1 else 0) 2) :
    Function.Injective v := by
  intro i j eq
  have pos : 0 < 32^(place j) := Nat.pow_pos (by decide)
  have a := (one i j).read pos (by decide) (by split <;> decide)
  have b := (one j j).read pos (by decide) (by split <;> decide)
  by_contra ne
  rw [eq,ite_eq_right ne] at a
  rw [ite_eq_left rfl] at b
  omega

/-- Reading a private digit in a sum of four terms counts the
occurrences of its owner. No carry reaches that digit. -/
private theorem digitB4 {v place : ℕ → ℕ}
    (one : ∀ i j, Chunk (32^(place j)) (v i) (if i=j then 1 else 0) 2) :
    B4 (fun n => ∃ i, n = v i) := by
  have inj := digitInjective one
  have read4 (i j k l z : ℕ) :
      (v i + v j + (v k + v l)) / 32^(place z) % 32 =
        [v i,v j,v k,v l].count (v z) := by
    have combined := ((one i z).add (one j z)).add ((one k z).add (one l z))
    have bit (x : ℕ) : (if x=z then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    have bi := bit i
    have bj := bit j
    have bk := bit k
    have bl := bit l
    rw [combined.read (Nat.pow_pos (by decide)) (by decide) (by omega)]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, inj.eq_iff]
    omega
  rintro _ _ _ _ _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨d,rfl⟩
    ⟨e,rfl⟩ ⟨f,rfl⟩ ⟨g,rfl⟩ ⟨h,rfl⟩ eq z
  by_cases hz : ∃ i, z = v i
  · obtain ⟨i,rfl⟩ := hz
    rw [← read4 a b c d i,← read4 e f g h i,eq]
  · have miss (i : ℕ) : z ≠ v i := fun he => hz ⟨i,he⟩
    rw [List.count_eq_zero.mpr (by simp [miss]),List.count_eq_zero.mpr (by simp [miss])]

theorem powers_b4 : B4 powers := by
  apply digitB4 (v := fun i => 32^(i+1)) (place := fun j => j+1)
  intro i j
  obtain ⟨r,q,lo,eq⟩ := onePower (i+1) (j+1)
  refine ⟨r,q,by omega,?_⟩
  simpa only [Nat.add_right_cancel_iff] using eq

private theorem oddDigit (t : ℕ → ℕ) (i j : ℕ) :
    Chunk (32^(2*j+1)) (32^(2*t i) + 32^(2*i+1)) (if i=j then 1 else 0) 2 := by
  have a := onePower (2*t i) (2*j+1)
  have b := onePower (2*i+1) (2*j+1)
  rw [ite_eq_right (by omega)] at a
  have bit : (if 2*i+1 = 2*j+1 then 1 else 0 : ℕ) = (if i=j then 1 else 0) := by
    split <;> split <;> omega
  rw [bit] at b
  simpa only [Nat.zero_add] using a.add b

theorem privatePowers_injective (t : ℕ → ℕ) :
    Function.Injective (fun i : ℕ => 32^(2*t i) + 32^(2*i+1) : ℕ → ℕ) :=
  digitInjective (place := fun j => 2*j+1) (oddDigit t)

theorem privatePowers_b4 (t : ℕ → ℕ) : B4 (privatePowers t) :=
  digitB4 (v := fun i => 32^(2*t i) + 32^(2*i+1)) (place := fun j => 2*j+1) (oddDigit t)

end Erdos338.Four.Pair
