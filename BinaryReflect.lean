import BinaryA
import BinaryBCD

/-!
Normalize the two blocks by admissible sign changes and permutations.
For the first form only pattern B can survive. For the second form
only C can survive. Record the zero entries in the original coordinates.
-/

namespace Erdos338.Binary.Five
set_option autoImplicit false
variable {P : Prop} {n a b c d r : ℤ}

private def Outcome (P : Prop) (n a b c d : ℤ) : Prop :=
  (¬ P ∧ (∃ m : ℤ, n = 3*m^2) ∧ (a=0 ∨ b=0 ∨ c=0 ∨ d=0)) ∨
  (P ∧ (∃ m : ℤ, n = 2*m^2) ∧ ((a=0 ∧ b=0) ∨ (c=0 ∧ d=0)))

/-- Once one residue is nonzero, every other nonzero residue equals
it or twice it up to sign. -/
private theorem alternatives {x y : ℤ} (hy : y%5 ≠ 0) (hx : x%5 ≠ 0) :
    x%5=y%5 ∨ (-x)%5=y%5 ∨ x%5=(2*(y%5))%5 ∨ (-x)%5=(2*(y%5))%5 := by
  rcases (show y%5=1 ∨ y%5=2 ∨ y%5=3 ∨ y%5=4 by omega) with h|h|h|h <;>
    rw [h] <;> norm_num <;> omega

private theorem matching (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5 ≠ 0) (hc : c%5 ≠ 0) : c%5=a%5 ∨ (-c)%5=a%5 := by
  rcases alternatives ha hc with e|e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · exact (h.ex.hit bad (by omega)).elim
  · exact (h.ex.hit bad (by omega)).elim

private theorem patternC (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=0) (hd : d%5=0) :
    Outcome P n a b c d := by
  by_cases hp : P
  · have hb' : Bad True n := by
      intro i j k l hh
      exact bad ⟨hh.1,fun _ => hh.2 trivial⟩
    have hh : Ad True n a b c d := ⟨h.1,fun _ => h.2 hp⟩
    obtain ⟨e,ec,ed⟩ := forcedC hb' hh ha hb hc hd
    refine Or.inr ⟨hp,⟨a,?_⟩,Or.inr ⟨ec,ed⟩⟩
    rw [← h.1,← e,ec,ed]
    ring
  · have hh : Ad P n c a d b := by
      refine ⟨?_,fun hy => (hp hy).elim⟩
      rw [← h.1]
      ring
    exact (hh.hit bad (by omega)).elim

private theorem zero_block (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5 ≠ 0) (hb : b%5 ≠ 0) (hc : c%5=0) (hd : d%5=0) :
    Outcome P n a b c d := by
  rcases alternatives ha hb with e|e|e|e
  · exact patternC bad h rfl e hc hd
  · simpa only [Outcome,neg_eq_zero] using patternC bad h.nb rfl e hc hd
  · exact (impossibleD bad h rfl e hc hd).elim
  · exact (impossibleD bad h.nb rfl e hc hd).elim

private theorem patternAB (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5=r) (hb : b%5=r) (hc : c%5=r) :
    Outcome P n a b c d := by
  by_cases hd : d%5=0
  · obtain ⟨e,f,g⟩ := forcedB bad h ha hb hc hd
    have hp : ¬ P := by
      intro hy
      exact (h.2 hy).2.2 (by rw [f])
    refine Or.inl ⟨hp,⟨a,?_⟩,Or.inr (Or.inr (Or.inr g))⟩
    rw [← h.1,← e,← f,g]
    ring
  · have ha' : a%5 ≠ 0 := by
      intro h0
      exact h.hit bad (by omega)
    rcases matching bad h.sw' ha' hd with e|e
    · exact (impossibleA bad h ha hb hc (e.trans ha)).elim
    · exact (impossibleA bad h.nd ha hb hc (e.trans ha)).elim

private theorem left_two (bad : Bad P n) (h : Ad P n a b c d)
    (hb : b%5 ≠ 0) (hc : c%5 ≠ 0) (e : c%5=a%5) :
    Outcome P n a b c d := by
  rcases matching bad h.ex.sw' hc hb with f|f
  · exact patternAB bad h rfl (f.trans e) e
  · simpa only [Outcome,neg_eq_zero] using patternAB bad h.nb rfl (f.trans e) e

private theorem nonzero_three (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5 ≠ 0) (hb : b%5 ≠ 0) (hc : c%5 ≠ 0) :
    Outcome P n a b c d := by
  rcases matching bad h ha hc with e|e
  · exact left_two bad h hb hc e
  · simpa only [Outcome,neg_eq_zero] using left_two bad h.nc hb (by omega) e

private theorem nonzero_block (bad : Bad P n) (h : Ad P n a b c d)
    (ha : a%5 ≠ 0) (hb : b%5 ≠ 0) : Outcome P n a b c d := by
  by_cases hc : c%5=0
  · by_cases hd : d%5=0
    · exact zero_block bad h ha hb hc hd
    · simpa only [Outcome,or_comm,and_comm] using nonzero_three bad h.sw' ha hb hd
  · exact nonzero_three bad h ha hb hc

private theorem normalize_blocks (bad : Bad P n) (h : Ad P n a b c d) :
    Outcome P n a b c d := by
  by_cases h0 : a%5=0 ∨ b%5=0
  · have hc : c%5 ≠ 0 := by
      intro he
      rcases h0 with e|e
      · exact h.hit bad (by omega)
      · exact h.sw.hit bad (by omega)
    have hd : d%5 ≠ 0 := by
      intro he
      rcases h0 with e|e
      · exact h.sw'.hit bad (by omega)
      · exact h.sw.sw'.hit bad (by omega)
    simpa only [Outcome,or_assoc,or_comm,or_left_comm] using nonzero_block bad h.ex hc hd
  · exact nonzero_block bad h (fun e => h0 (Or.inl e)) (fun e => h0 (Or.inr e))

theorem obstruct_f {n : ℤ} (bad : ∀ a b c d : ℤ, a^2+b^2+c^2+d^2=n → ¬ Cross a b c d)
    {x y z w : ℤ} (h : x^2+y^2+z^2+w^2=n) :
    (∃ m : ℤ, n = 3*m^2) ∧ (x=0 ∨ y=0 ∨ z=0 ∨ w=0) := by
  have hb : Bad False n := fun {_ _ _ _} e => bad _ _ _ _ e.1
  have hh : Ad False n x y z w := ⟨h,False.elim⟩
  simpa [Outcome] using normalize_blocks hb hh

theorem obstruct_g {n : ℤ} (bad : ∀ a b c d : ℤ,
    a^2+b^2+c^2+d^2=n → Mixed a b c d → ¬ Cross a b c d)
    {x y z w : ℤ} (h : x^2+y^2+z^2+w^2=n) (hm : Mixed x y z w) :
    (∃ m : ℤ, n = 2*m^2) ∧ ((x=0 ∧ y=0) ∨ (z=0 ∧ w=0)) := by
  have hb : Bad True n := fun {_ _ _ _} e => bad _ _ _ _ e.1 (e.2 trivial)
  have hh : Ad True n x y z w := ⟨h,fun _ => hm⟩
  simpa [Outcome] using normalize_blocks hb hh

end Erdos338.Binary.Five
