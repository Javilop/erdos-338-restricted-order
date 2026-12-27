import BinaryPrefix

/-! A depth-four obstruction for probes at coordinates 0 through 11.
Nineteen genuine primitive forms suffice. The decision-tree obstruction
itself does not assume the classification by orders. -/

namespace Erdos338.Binary
set_option autoImplicit false

private abbrev Tests := List (List ℕ)

private def inputs : List (ℤ × ℤ × ℤ) := [
  (1,0,4), (1,0,5), (1,0,9), (1,0,10), (1,0,11), (1,1,6),
  (2,0,5), (2,1,3), (2,1,7), (2,2,3), (2,2,5), (2,2,7),
  (3,1,6), (3,2,7), (4,3,5), (4,3,10), (5,2,6), (5,4,7), (9,8,10)]

private def trials : Tests := [
  [1,4,5,8,9], [1,4,5,6,9], [1,4,9,10], [1,4,9,10,11], [1,4,9,11],
  [1,4,6,8,9], [2,5,7,8], [2,3,4,6,8,9], [2,7,8,10], [2,3,7,8,10],
  [2,5,8,9], [2,7,8,11], [3,6,8,10], [3,7,8], [4,5,6], [4,10,11],
  [5,6,9], [5,7,8], [9,10,11]]

private theorem certified :
    (∀ p ∈ inputs, Reduced p.1 p.2.1 p.2.2 ∧ Positive p.1 p.2.1 p.2.2 ∧
      Nat.gcd (Nat.gcd p.1.natAbs p.2.1.natAbs) p.2.2.natAbs = 1) ∧
    inputs.map (fun p => visible p.1 p.2.1 p.2.2 11) = trials := by
  unfold Reduced Positive
  decide +kernel

private theorem genuine (x : List ℕ) (hx : x ∈ trials) :
    ∃ A : Set ℕ, Family A ∧ initial A 11 = x := by
  rw [← certified.2] at hx
  obtain ⟨⟨a,b,c⟩,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨r,pos,g⟩ := certified.1 (a,b,c) hp
  refine ⟨values a b c, ⟨a,b,c,pos,?_,rfl⟩, read_box r le_rfl⟩
  intro d hd ha hb hc
  have t := Nat.dvd_gcd (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ha)
    (Int.natAbs_dvd_natAbs.mpr hb)) (Int.natAbs_dvd_natAbs.mpr hc)
  rw [g] at t
  have := Nat.eq_one_of_dvd_one t
  omega

private def mixed (xs : Tests) : Bool :=
  xs.any rows.contains && xs.any (fun x => !rows.contains x)

private def keep (xs : Tests) (n : ℕ) (b : Bool) : Tests :=
  xs.filter (fun x => x.contains n == b)

/-- A leaf cannot work on a mixed set. After each possible probe
the adversary can retain one branch that still defeats the budget. -/
private def adversary : ℕ → Tests → Bool
  | 0, xs => mixed xs
  | d+1, xs =>
    mixed xs && (List.range 12).all fun n =>
      adversary d (keep xs n false) || adversary d (keep xs n true)

private theorem defeat {d : ℕ} (T : QueryTree d) {xs : Tests}
    (h : adversary d xs = true) :
    ¬ ∀ x ∈ xs, T.run x.contains = rows.contains x := by
  induction T generalizing xs with
  | @answer d v =>
    intro H
    have hm : mixed xs = true := by
      cases d with
      | zero => exact h
      | succ _ => exact ((Bool.and_eq_true _ _).mp h).1
    simp only [mixed, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hm
    obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := hm
    have e : rows.contains x = rows.contains y := (H x hx).symm.trans (H y hy)
    rw [ex,ey] at e
    contradiction
  | ask n _ _ ihl ihr =>
    intro H
    simp only [adversary, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    rcases h.2 n.val (List.mem_range.mpr n.isLt) with hl | hr
    · apply ihl hl
      intro x hx
      simp only [keep, List.mem_filter, beq_iff_eq] at hx
      simpa only [QueryTree.run, hx.2, Bool.false_eq_true, ↓reduceIte] using H x hx.1
    · apply ihr hr
      intro x hx
      simp only [keep, List.mem_filter, beq_iff_eq] at hx
      simpa only [QueryTree.run, hx.2, ↓reduceIte] using H x hx.1

private theorem blocked : adversary 4 trials = true := by
  decide +kernel

open scoped Classical

private theorem read_initial (A : Set ℕ) {d : ℕ} (T : QueryTree d) :
    T.run (fun n => decide (n ∈ A)) = T.run (initial A 11).contains := by
  induction T with
  | answer _ => rfl
  | ask n _ _ ihl ihr =>
    have hn : decide (n.val ∈ A) = (initial A 11).contains n.val := by
      apply Bool.eq_iff_iff.mpr
      simp [mem_initial, show n.val ≤ 11 by omega]
    simp only [QueryTree.run, hn, ihl, ihr]

/-- Classifying the visible exceptional rows needs at least five probes,
even allowing repeated positions and a free choice of the next position. -/
theorem no_four_rows :
    ¬ ∃ Q : QueryTree 4, ∀ A : Set ℕ, Family A →
      (initial A 11 ∈ rows ↔ Q.run (fun n => decide (n ∈ A)) = true) := by
  rintro ⟨Q,H⟩
  apply defeat Q blocked
  intro x hx
  obtain ⟨A,hA,rfl⟩ := genuine x hx
  rw [← read_initial A Q]
  exact Bool.eq_iff_iff.mpr ((H A hA).symm.trans List.contains_iff_mem.symm)

/-- Together with smaller_tests, this makes five probes optimal within
the initial segment, conditional on the arithmetic order table. -/
theorem no_four (T : Classification) :
    ¬ ∃ Q : QueryTree 4, ∀ A : Set ℕ, Family A →
      (basisOrder A ≠ restrictedOrder A ↔ Q.run (fun n => decide (n ∈ A)) = true) := by
  rintro ⟨Q,H⟩
  exact no_four_rows ⟨Q, fun A hA => (prefix_iff T hA).symm.trans (H A hA)⟩

end Erdos338.Binary
