import BinaryForm

/-! All finite comparisons here use the kernel's own reduction. -/

namespace Erdos338.Binary
set_option autoImplicit false

def rows : List (List ℕ) :=
  [[1,3,4,7,9], [1,3,4,5,9,11], [1,4,5,6,9], [1,4,9,10,11], [2,3,7,8,10], [2,5,7,8]]

def seven : List (ℤ × ℤ × ℤ) :=
  [(1,1,1), (1,0,3), (1,1,3), (1,0,5), (1,0,10), (2,2,3), (2,0,5)]

def box : List ℤ := [-4,-3,-2,-1,0,1,2,3,4]

def samples (a b c : ℤ) : List ℤ :=
  box.flatMap fun x => box.map fun y => value a b c x y

def visible (a b c : ℤ) (m : ℕ) : List ℕ :=
  (List.range (m+1)).filter fun n => decide (0 < n) && (samples a b c).contains n

theorem finite_test :
    ∀ (i : Fin 2) (j : Fin 3) (k : Fin 10),
    let a : ℤ := (i.val : ℤ) + 1
    let b : ℤ := j.val
    let c : ℤ := (k.val : ℤ) + 1
    b ≤ a → a ≤ c → (visible a b c 11 ∈ rows ↔ (a,b,c) ∈ seven) := by
  decide +kernel

theorem finite_sharp :
    visible 1 0 10 10 = [1,4,9,10] ∧ visible 1 1 10 10 = [1,4,9,10] ∧
    visible 1 0 10 11 = [1,4,9,10,11] ∧ visible 1 1 10 11 = [1,4,9,10] := by
  decide +kernel

end Erdos338.Binary
