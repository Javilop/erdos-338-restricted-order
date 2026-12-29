import PairExamples
import PairPowers
import PairOrders

/-!
Arbitrary failure patterns at arbitrarily large common indices.
The primary set, the extra tags and the excluded run length are fixed.
This comparison is independent of the proof of the positive criterion.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair

/-- All indices in a dyadic block use its right endpoint as their
common parameter for the even digit position. -/
def blockTop (i : ℕ) : ℕ := 2 ^ (i.log2 + 1)

def blockP : ℕ → Prop := privatePowers blockTop

theorem blockP_b4 : B4 blockP := privatePowers_b4 blockTop

theorem blockP_low : ∀ n, blockP n → 3 ≤ n := privatePowers_low blockTop

theorem blockP_unbounded : UnboundedData blockP := by
  intro m
  obtain ⟨n, pn, big⟩ := privatePowers_unbounded blockTop m
  exact ⟨n, big, pn⟩

/-- The anchor and the next r points have the same high digit. -/
private theorem crowded (r N : ℕ) :
    ∃ (a : ℕ) (x : Fin r → ℕ), blockP a ∧ StrictMono x ∧
      ∀ i, N < x i ∧ blockP (x i) ∧ a < x i ∧ x i ≤ 2*a := by
  let k := N+r+1
  let B : ℕ := 2^k
  let H : ℕ := 32^(2*(2*B))
  let y (i : ℕ) := H + 32^(2*i+1)
  have size : N+r+1 < B := Nat.lt_pow_self (by decide)
  have height : 2*(2*B) < H := Nat.lt_pow_self (by decide)
  have common (i : ℕ) (low : B ≤ i) (high : i < 2*B) : blockTop i = 2*B := by
    have e : i.log2 = k := by
      apply (Nat.log2_eq_iff (by omega)).mpr
      refine ⟨low, ?_⟩
      rw [Nat.pow_succ]
      change i < B*2
      omega
    rw [blockTop, e, Nat.pow_succ]
    change B*2 = 2*B
    omega
  have mem (i : ℕ) (low : B ≤ i) (high : i < 2*B) : blockP (y i) := by
    refine ⟨i, ?_⟩
    rw [common i low high]
  have mono : StrictMono y := by
    intro i j ij
    have step : (32 : ℕ)^(2*i+1) < 32^(2*j+1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.add_lt_add_left step H
  refine ⟨y B, fun i => y (B+1+i.val), mem B le_rfl (by omega), ?_, ?_⟩
  · intro i j ij
    have : i.val < j.val := ij
    exact mono (by omega)
  · intro i
    let j := B+1+i.val
    have low : B < j := by dsimp [j]; omega
    have high : j < 2*B := by dsimp [j]; omega
    have small : (32 : ℕ)^(2*j+1) ≤ H := Nat.pow_le_pow_right (by decide) (by omega)
    change N < y j ∧ blockP (y j) ∧ y B < y j ∧ y j ≤ 2*y B
    have above : H ≤ y B := Nat.le_add_right _ _
    have below : y j ≤ H + H := Nat.add_le_add le_rfl small
    have tall : N < H := by omega
    exact ⟨tall.trans_le (Nat.le_add_right _ _), mem j low.le high, mono low, by omega⟩

/-- A fixed repeated representation works for every value of the mask. -/
private theorem repeatedLine (W : ℕ → Prop) (i : ℕ) :
    collision (basis blockP blockP twoTags W) 3 (line i) := by
  have four : 4 ∈ basis blockP blockP twoTags W := Or.inr (Or.inl rfl)
  have slot : column blockP blockP W (40*i+2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  have mult : 3*(40*i+2) ∈ basis blockP blockP twoTags W :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨_, slot, rfl⟩)))
  have pos : 0 < 3*(40*i+2) := by omega
  refine ⟨{4,4,3*(40*i+2)}, ?_, by simp, by simp, ?_⟩
  · simp [four, mult, pos]
  · simp [line]
    omega

private theorem slotFailure {W : ℕ → Prop} {x : ℕ} (px : blockP x) :
    line x ∉ resSumset (basis blockP blockP twoTags W) 3 ↔ ¬ W (x-2) := by
  have := blockP_low x px
  constructor
  · intro bad ok
    have word : Word twoTags W x 0 :=
      ⟨1, x-2, by unfold twoTags; decide, by unfold twoTags; decide,
        by decide, ok, by omega⟩
    exact bad (wordRow word)
  · intro off
    apply obstruction (by omega)
    refine ⟨px, px, ?_⟩
    rintro ⟨t, u, v, ht, hu, lt, hv, eq⟩
    unfold twoTags at ht hu
    exact off (by rwa [show x-2=v by omega])

/-- The same r indices work for all patterns. Different patterns give
different bases and different shadows. Every shadow remains unbounded,
and all run tests stop at length four. -/
theorem independentFailures (r N : ℕ) :
    ∃ (x : Fin r → ℕ) (U : (Fin r → Prop) → ℕ → Prop),
      StrictMono x ∧ (∀ i, N < x i ∧ blockP (x i)) ∧
      Function.Injective (fun F => basis blockP blockP twoTags (U F)) ∧
      Function.Injective (fun F => shadow blockP blockP twoTags (U F)) ∧
      ∀ F, ¬ Run (shadow blockP blockP twoTags (U F)) 4 ∧
        UnboundedData (shadow blockP blockP twoTags (U F)) ∧
        UnboundedData (U F) ∧ UnboundedData (fun v => ¬ U F v) ∧
        ∀ i, collision (basis blockP blockP twoTags (U F)) 3 (line (x i)) ∧
          (line (x i) ∉ resSumset (basis blockP blockP twoTags (U F)) 3 ↔ F i) := by
  obtain ⟨a, x, pa, mono, loc⟩ := crowded r N
  obtain ⟨b, big, pb⟩ := blockP_unbounded (2*a)
  let d := b-a
  have hd : 0 < d := by dsimp [d]; omega
  have pd : blockP (a+d) := by rwa [show a+d=b by dsimp [d]; omega]
  let code (F : Fin r → Prop) (n : ℕ) := ∃ i, x i = n ∧ F i
  let U (F : Fin r → Prop) := masked blockP (code F) a d
  have read (F : Fin r → Prop) (i : Fin r) : code F (x i) ↔ F i := by
    constructor
    · rintro ⟨j, eq, hj⟩
      exact mono.injective eq ▸ hj
    · exact fun hi => ⟨i, rfl, hi⟩
  have control (F : Fin r → Prop) :=
    maskedExamples blockP_b4 blockP_low blockP_unbounded pa hd pd (code F)
  have atPoint (F : Fin r → Prop) (i : Fin r) :
      (U F (x i-2) ↔ ¬ F i) ∧
      (shadow blockP blockP twoTags (U F) (x i+b) ↔ F i) := by
    obtain ⟨_, pi, low, high⟩ := loc i
    obtain ⟨slot, pair⟩ := (control F).2.2.2.2 (x i) pi low high
    exact ⟨slot.trans (not_congr (read F i)), (pair b pb big).trans (read F i)⟩
  have inj : Function.Injective (fun F => shadow blockP blockP twoTags (U F)) := by
    intro F G same
    change shadow blockP blockP twoTags (U F) = shadow blockP blockP twoTags (U G) at same
    funext i
    apply propext
    rw [← (atPoint F i).2, ← (atPoint G i).2, same]
  refine ⟨x, U, mono, fun i => ⟨(loc i).1, (loc i).2.1⟩, ?_, inj, ?_⟩
  · intro F G same
    exact inj (congrArg (shadow blockP blockP twoTags)
      (basis_injective blockP blockP twoTags same))
  · intro F
    obtain ⟨stop, large, on, off, _⟩ := control F
    refine ⟨stop, large, on, off, ?_⟩
    intro i
    refine ⟨repeatedLine (U F) (x i), ?_⟩
    rw [slotFailure (loc i).2.1, (atPoint F i).1, not_not]

/-- At fixed primary data and fixed excluded run length there is no
uniform bound on either the number or the location of missing collisions. -/
theorem noBound (r N : ℕ) :
    ∃ (W : ℕ → Prop) (x : Fin r → ℕ),
      ¬ Run (shadow blockP blockP twoTags W) 4 ∧ StrictMono x ∧
      ∀ i, N < x i ∧ collision (basis blockP blockP twoTags W) 3 (x i) ∧
        x i ∉ resSumset (basis blockP blockP twoTags W) 3 := by
  obtain ⟨x, U, mono, loc, _, _, patterns⟩ := independentFailures r N
  let F : Fin r → Prop := fun _ => True
  obtain ⟨stop, _, _, _, bits⟩ := patterns F
  refine ⟨U F, fun i => line (x i), stop, ?_, ?_⟩
  · intro i j ij
    have := mono ij
    dsimp [line]
    omega
  · intro i
    have := (loc i).1
    exact ⟨by dsimp [line]; omega, (bits i).1, (bits i).2.mpr trivial⟩

end Erdos338.Four.Pair
