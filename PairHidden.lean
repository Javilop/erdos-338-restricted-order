import PairProbe
import PairRecover

/-!
For a basis in the integer family the parameter need not be supplied.
The observer knows the basis by membership and reads its fourth column.
The scan terminates at the second omission. One further test suffices.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair.Param
open scoped Classical
noncomputable section

def absent (A : Set ℕ) (x : ℕ) : Prop := 2 ≤ x ∧ ¬ readW A (x-2)

def scan (A : Set ℕ) (x y : ℕ) : Prop :=
  absent A x ∧ absent A y ∧ x < y ∧ ∀ t, absent A t → t < y → t = x

def pick (A : Set ℕ) (x y : ℕ) : ℕ :=
  if powers (x+y) ∧ readW A (32*(x+y)-x-2) then y else x

private theorem slot (a : ℕ) : readW (member (gate a)) = gate a := by
  funext v
  exact propext (readChannel v)

private theorem scanned (a x y : ℕ) :
    scan (member (gate a)) x y ↔ FirstTwo a x y := by
  unfold scan absent
  rw [slot]
  rfl

theorem terminates {a : ℕ} (ha : 2 ≤ a) : ∃ x y, scan (member (gate a)) x y := by
  obtain ⟨x,y,h⟩ := firstTwo ha
  exact ⟨x,y,(scanned _ _ _).mpr h⟩

theorem recover {a x y : ℕ} (ha : 2 ≤ a) (h : scan (member (gate a)) x y) :
    pick (member (gate a)) x y = a := by
  have two := (scanned _ _ _).mp h
  have hx := two.1.1
  have lt := two.2.2.1
  unfold pick
  rw [slot]
  rcases candidates ha two with rfl | rfl
  · exact ite_eq_right (fun p => (probe hx lt p.1).1 p.2)
  · have sum := sumIfSecond two rfl
    exact ite_eq_left ⟨sum, (probe hx lt sum).2⟩

/-- All information in the result after the equivalence signs is read
from A. The parameter occurs only in the promise on the input. -/
theorem hidden {A : Set ℕ} (family : ∃ a : ℕ, 2 ≤ a ∧ A = member (gate a)) :
    (∃ x y, scan A x y) ∧ basisOrder A = 3 ∧
    ∀ x y, scan A x y →
      (restrictedOrder A = 3 ↔ ¬ ∃ m : ℕ, pick A x y = 2^m) ∧
      (restrictedOrder A = 4 ↔ ∃ m : ℕ, pick A x y = 2^m) := by
  obtain ⟨a,ha,rfl⟩ := family
  refine ⟨terminates ha,(orders ha).1,?_⟩
  intro x y h
  rw [recover ha h]
  exact (orders ha).2

end
end Erdos338.Four.Pair.Param
