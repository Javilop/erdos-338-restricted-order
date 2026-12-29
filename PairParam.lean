import PairFamily

/-!
One arithmetic parameter controls the outcome on fixed primary columns.
The positive proof examines the translated pair data. For a power of
two the common powers produce every required run explicitly.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair.Param

def gate (a v : ℕ) : Prop :=
  ¬ powers (v+2+a) ∧ ¬ ∃ j : ℕ, 0 < j ∧ v+2 = a^j

private theorem factor {a b k : ℕ} (eq : a*b = 2^k) : ∃ m : ℕ, a = 2^m := by
  induction k generalizing a b with
  | zero =>
    exact ⟨0, Nat.eq_one_of_mul_eq_one_right eq⟩
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^k)] at eq
    by_cases even : a % 2 = 0
    · obtain ⟨c, hc⟩ : ∃ c, a = 2*c := ⟨a/2, by omega⟩
      rw [hc, Nat.mul_assoc] at eq
      obtain ⟨m, hm⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq)
      exact ⟨m+1, by rw [hc, hm, Nat.pow_succ, Nat.mul_comm]⟩
    · have odd : a % 2 = 1 := by omega
      have hb : b % 2 = 0 := by
        have h : (a*b)%2 = 0 := by omega
        rwa [Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod] at h
      obtain ⟨c, hc⟩ : ∃ c, b = 2*c := ⟨b/2, by omega⟩
      rw [hc, Nat.mul_left_comm] at eq
      exact ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq)

theorem separate {a x : ℕ} (bad : ¬ ∃ m : ℕ, a = 2^m)
    (px : powers x) : ¬ ∃ j : ℕ, 0 < j ∧ x = a^j := by
  obtain ⟨i, hx⟩ := px
  rintro ⟨j, pos, hj⟩
  cases j with
  | zero => omega
  | succ j =>
    apply bad
    apply factor (b := a^j) (k := 5*(i+1))
    rw [Nat.mul_comm, ← Nat.pow_succ, ← hj, hx, Nat.pow_mul]

/-- Two different primary points cannot both survive the same positive
translation into the primary set. -/
theorem positive {a : ℕ} (ha : 2 ≤ a) (bad : ¬ ∃ m : ℕ, a = 2^m) :
    ¬ Run (shadow powers powers twoTags (gate a)) 4 := by
  apply stopByPairs powers_b4 powers_low
  intro x y px py gap
  have := powers_low x px
  have := powers_low y py
  unfold gate
  rw [show x-2+2=x by omega, show y-2+2=y by omega]
  by_cases hit : powers (x+a)
  · refine Or.inr ⟨?_, separate bad py⟩
    intro hy
    have := uniquePair powers_b4 hit py hy px (by omega)
    omega
  · exact Or.inl ⟨hit, separate bad px⟩

private def point (m i : ℕ) := 32^(m*(i+1))

private theorem primaryPoint {m : ℕ} (hm : 0 < m) (i : ℕ) :
    powers (point m i) := by
  have h : 0 < m*(i+1) := Nat.mul_pos hm (by omega)
  refine ⟨m*(i+1)-1, ?_⟩
  rw [show m*(i+1)-1+1=m*(i+1) by omega]
  rfl

private theorem step {m i j : ℕ} (hm : 0 < m) (ij : i < j) :
    32*point m i ≤ point m j := by
  have h : m*(i+1) < m*(j+1) := Nat.mul_lt_mul_of_pos_left (by omega) hm
  have p := Nat.pow_le_pow_right (n := 32) (by decide)
    (show m*(i+1)+1 ≤ m*(j+1) by omega)
  rw [Nat.pow_succ, Nat.mul_comm] at p
  exact p

private theorem blocked {m : ℕ} (i t : ℕ) :
    ¬ Word twoTags (gate (2^m)) (point m i) t := by
  rintro ⟨u, v, ht, hu, lt, hv, eq⟩
  unfold twoTags at ht hu
  apply hv.2
  refine ⟨5*(i+1), by omega, ?_⟩
  rw [show v+2=point m i by omega]
  unfold point
  rw [← Nat.pow_mul, Nat.mul_left_comm m 5, Nat.pow_mul 2 5]

private theorem red {m i j : ℕ} (hm : 0 < m) (ij : i < j) :
    shadow powers powers twoTags (gate (2^m)) (point m i + point m j) := by
  have pi := primaryPoint hm i
  have pj := primaryPoint hm j
  have ne : point m i ≠ point m j := by
    have := powers_low _ pi
    have := step hm ij
    omega
  have pair : pairs powers (point m i + point m j) :=
    ⟨_, _, pi, pj, ne, rfl⟩
  refine ⟨pair, pair, ?_⟩
  rintro ⟨x, y, t, r, px, py, _, eq, wx, wy, _⟩
  rcases uniquePair powers_b4 px py pi pj eq with ⟨hx, _⟩ | ⟨_, hy⟩
  · exact blocked (m := m) i t (hx ▸ wx)
  · exact blocked (m := m) i r (hy ▸ wy)

/-- The first two common powers serve as anchors for every finite length. -/
theorem negative {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Run (shadow powers powers twoTags (gate (2^m))) k := by
  have ab := step hm (show 0 < 1 by decide)
  have low := powers_low _ (primaryPoint hm 0)
  refine ⟨point m 0 + point m 1, point m 1 - point m 0,
    fun i => point m 0 + point m (i+2), red hm (by decide), by omega, ?_, ?_, ?_⟩
  · intro i _
    constructor
    · exact red hm (by omega)
    · dsimp
      rw [show point m 0 + point m (i+2) + (point m 1 - point m 0) =
        point m 1 + point m (i+2) by omega]
      exact red hm (by omega)
  · intro i j ij _
    have := step hm (show i+2 < j+2 by omega)
    have := step hm (show 0 < i+2 by omega)
    dsimp
    omega
  · intro i j ij _ _
    exact ⟨_, red hm (show i+2 < j+2 by omega), by dsimp; omega⟩

/-- The order criterion read from the basis has an arithmetic answer. -/
theorem decision {a : ℕ} (ha : 2 ≤ a) :
    fromSet (member (gate a)) ↔ ¬ ∃ m : ℕ, a = 2^m := by
  have p0 : ¬ powers 0 := fun p => (by have := powers_low 0 p; omega)
  obtain ⟨p, q, e, w⟩ := readBack (E := twoTags) (W := gate a) p0 p0
  unfold fromSet member
  rw [p, q, e, w]
  constructor
  · rintro ⟨k, _, stop⟩ ⟨m, rfl⟩
    have hm : 0 < m := by
      by_contra zero
      rw [show m=0 by omega] at ha
      omega
    exact stop (negative hm k)
  · exact fun bad => ⟨4, by decide, positive ha bad⟩

theorem fortyOne {a : ℕ} (ha : 2 ≤ a) (bad : ¬ ∃ m : ℕ, a = 2^m)
    {x : ℕ → ℕ} (inc : StrictMono x) : tetrahedron (member (gate a)) 3 x 41 :=
  force powers_b4 (by decide : 0 < 4) (positive ha bad) inc

/-- Exact ordinary and restricted orders, without an extra hypothesis about
the availability of distinct summands. -/
theorem orders {a : ℕ} (ha : 2 ≤ a) :
    basisOrder (member (gate a)) = 3 ∧
    (restrictedOrder (member (gate a)) = 3 ↔ ¬ ∃ m : ℕ, a = 2^m) ∧
    (restrictedOrder (member (gate a)) = 4 ↔ ∃ m : ℕ, a = 2^m) := by
  have p0 : ¬ powers 0 := fun p => (by have := powers_low 0 p; omega)
  obtain ⟨h,yes,no⟩ := exactOrders (E := twoTags) (W := gate a) powers_b4 powers_b4 p0 p0
  exact ⟨h,yes.trans (decision ha),no.trans ((not_congr (decision ha)).trans not_not)⟩

end Erdos338.Four.Pair.Param
