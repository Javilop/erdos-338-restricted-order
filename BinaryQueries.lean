import BinaryBox

/-! Two smaller tests on the same prefix. An affirmative answer denotes
one of the exceptional rows. Both tests take a membership oracle, and
the adaptive tree carries a depth bound in its type. -/

namespace Erdos338.Binary
set_option autoImplicit false

def probes : List ℕ := [1,2,3,5,6,7,10,11]

def projections : List (List ℕ) :=
  [[1,3,7], [1,3,5,11], [1,5,6], [1,10,11], [2,3,7,10], [2,5,7]]

def askEight (f : ℕ → Bool) : Bool :=
  projections.contains (probes.filter f)

inductive QueryTree : ℕ → Type
  | answer {d : ℕ} (v : Bool) : QueryTree d
  | ask {d : ℕ} (n : Fin 12) (absent present : QueryTree d) : QueryTree (d+1)

def QueryTree.run {d : ℕ} (f : ℕ → Bool) : QueryTree d → Bool
  | .answer v => v
  | .ask n l r => if f n.val then r.run f else l.run f

/-- Node arguments are (position, absent branch, present branch). -/
def fiveTree : QueryTree 5 :=
  .ask 1
    (.ask 2 (.answer false)
      (.ask 4
        (.ask 5
          (.ask 3 (.answer false) (.answer true))
          (.ask 7 (.answer false) (.answer true)))
        (.answer false)))
    (.ask 5
      (.ask 11
        (.ask 3 (.answer false) (.answer true))
        (.ask 10 (.answer false) (.answer true)))
      (.ask 3
        (.ask 6 (.answer false) (.answer true))
        (.answer true)))

open scoped Classical

def Eight (A : Set ℕ) : Prop := askEight (fun n => decide (n ∈ A)) = true
def Five (A : Set ℕ) : Prop := fiveTree.run (fun n => decide (n ∈ A)) = true

private abbrev Agreement (l : List ℕ) : Prop :=
  (l ∈ rows ↔ askEight l.contains = true) ∧
  (l ∈ rows ↔ fiveTree.run l.contains = true)

theorem query_card : probes.length = 8 ∧ probes.Nodup ∧
    (∀ n ∈ probes, 1 ≤ n ∧ n ≤ 11) ∧
    rows.map (fun l => probes.filter l.contains) = projections := by
  decide +kernel

private theorem finiteQueries :
    ∀ (i : Fin 2) (j : Fin 3) (k : Fin 12),
    let a : ℤ := (i.val : ℤ) + 1
    let b : ℤ := j.val
    let c : ℤ := (k.val : ℤ) + 1
    b ≤ a → a ≤ c → Agreement (visible a b c 11) := by
  decide +kernel

variable {a b c : ℤ}

private theorem read_probe (A : Set ℕ) {n : ℕ} (h : n ≤ 11) :
    decide (n ∈ A) = (initial A 11).contains n := by
  apply Bool.eq_iff_iff.mpr
  simp [mem_initial, h]

private theorem read_adaptive (A : Set ℕ) {d : ℕ} (T : QueryTree d) :
    T.run (fun n => decide (n ∈ A)) = T.run (initial A 11).contains := by
  induction T with
  | answer _ => rfl
  | ask n _ _ ihl ihr =>
    simp only [QueryTree.run, read_probe A (show n.val ≤ 11 by omega), ihl, ihr]

private theorem from_agreement (A : Set ℕ) (h : Agreement (initial A 11)) :
    (initial A 11 ∈ rows ↔ Eight A) ∧ (initial A 11 ∈ rows ↔ Five A) := by
  have he : probes.filter (fun n => decide (n ∈ A)) =
      probes.filter (initial A 11).contains := by
    apply List.filter_congr
    intro n hn
    exact read_probe A (query_card.2.2.1 n hn).2
  unfold Eight Five askEight
  rw [he, read_adaptive]
  exact h

private theorem axis (r : Reduced a b c) {n : ℕ} (hc : (n : ℤ) < c) :
    n ∈ values a b c ↔ 0 < n ∧ ∃ x : ℤ, a*x^2 = n := by
  constructor
  · rintro ⟨hp,x,y,e⟩
    have hz : y = 0 := by
      by_contra hy
      have := height r x hy
      omega
    exact ⟨hp, x, by simpa [hz, value] using e⟩
  · rintro ⟨hp,x,e⟩
    exact ⟨hp,x,0,by simpa [value] using e⟩

private theorem axis_large (a : ℤ) {n : ℕ} (ha : (n : ℤ) < a) :
    ¬ (0 < n ∧ ∃ x : ℤ, a*x^2 = n) := by
  rintro ⟨hp,x,e⟩
  by_cases hx : x = 0
  · simp [hx] at e
    omega
  have := le_mul_of_one_le_right (show 0 ≤ a by omega) (square_one hx)
  omega

private theorem clip (r : Reduced a b c) (hc : 11 < c) :
    Reduced (min a 12) 1 12 ∧
    initial (values a b c) 11 = initial (values (min a 12) 1 12) 11 := by
  have ha := r.1
  have h : Reduced (min a 12) 1 12 := by unfold Reduced; omega
  refine ⟨h, ?_⟩
  unfold initial
  apply List.filter_congr
  intro i hi
  have hi' : i ≤ 11 := by simp at hi; omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, decide_eq_true_iff, axis r (show (i : ℤ) < c by omega), axis h (show (i : ℤ) < 12 by omega)]
  by_cases hl : a ≤ 11
  · rw [min_eq_left (show a ≤ 12 by omega)]
  · exact iff_of_false (axis_large a (by omega)) (axis_large _ (by omega))

/-- Prefix compression preserves primitivity. It uses [a,1,12] or
[12,1,12] when c is outside the visible range. -/
theorem prefix_representative (r : Reduced a b c) (p : Primitive a b c) :
    ∃ d e f : ℤ, Reduced d e f ∧ Primitive d e f ∧ f ≤ 12 ∧
      initial (values a b c) 11 = visible d e f 11 := by
  by_cases hc : c ≤ 11
  · exact ⟨a,b,c,r,p,by omega,read_box r le_rfl⟩
  have ⟨h,e⟩ := clip r (by omega)
  refine ⟨_,_,_,h,?_,le_rfl,e.trans (read_box h le_rfl)⟩
  intro d hd _ h1 _
  exact le_antisymm (Int.le_of_dvd (by decide) h1) (by omega)

private theorem no_small (r : Reduced a b c) (ha : 2 < a) :
    Agreement (initial (values a b c) 11) := by
  let L := initial (values a b c) 11
  have no : ∀ i : ℕ, i ≤ 2 → i ∉ L := by
    intro i hi h
    have hc := r.2.2.2
    have h' := (mem_initial.mp h).2
    exact axis_large a (show (i:ℤ) < a by omega)
      ((axis r (show (i:ℤ) < c by omega)).mp h')
  have h1 := no 1 (by decide)
  have h2 := no 2 le_rfl
  have hr : L ∉ rows := by
    have test : ∀ l ∈ rows, 1 ∈ l ∨ 2 ∈ l := by decide
    exact fun h => (test L h).elim h1 h2
  have hp : probes.filter L.contains ∉ projections := by
    have test : ∀ l ∈ projections, 1 ∈ l ∨ 2 ∈ l := by decide
    intro h
    rcases test _ h with t | t
    · simp [h1] at t
    · simp [h2] at t
  have hf : fiveTree.run L.contains = false := by
    simp [fiveTree, QueryTree.run, h1, h2]
  change Agreement L
  simp [Agreement, askEight, hr, hp, hf]

private theorem bounded_queries (r : Reduced a b c) (ha2 : a ≤ 2) (hc : c ≤ 12) :
    Agreement (visible a b c 11) := by
  obtain ⟨ha,hb,hba,hac⟩ := r
  let i : Fin 2 := ⟨(a-1).toNat, by omega⟩
  let j : Fin 3 := ⟨b.toNat, by omega⟩
  let k : Fin 12 := ⟨(c-1).toNat, by omega⟩
  have h := finiteQueries i j k
  dsimp only at h
  rw [show (i.val : ℤ) + 1 = a by dsimp [i]; omega,
      show (j.val : ℤ) = b by dsimp [j]; omega,
      show (k.val : ℤ) + 1 = c by dsimp [k]; omega] at h
  exact h hba hac

/-- Both query classifiers are correct on every reduced form.
The equivalence is about row membership and needs no order theorem. -/
theorem queries (r : Reduced a b c) :
    (initial (values a b c) 11 ∈ rows ↔ Eight (values a b c)) ∧
    (initial (values a b c) 11 ∈ rows ↔ Five (values a b c)) := by
  apply from_agreement
  by_cases ha : a ≤ 2
  · by_cases hc : c ≤ 11
    · rw [read_box r le_rfl]
      exact bounded_queries r ha (by omega)
    have ⟨h,e⟩ := clip r (by omega)
    rw [e, read_box h le_rfl]
    exact bounded_queries h (by omega) le_rfl
  · exact no_small r (by omega)

theorem eight_correct (r : Reduced a b c) :
    initial (values a b c) 11 ∈ rows ↔ Eight (values a b c) :=
  (queries r).1

theorem five_correct (r : Reduced a b c) :
    initial (values a b c) 11 ∈ rows ↔ Five (values a b c) :=
  (queries r).2

end Erdos338.Binary
