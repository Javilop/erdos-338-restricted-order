import PairRows
import PairAlign

/-!
Two columns of the order-three basis. The first is fixed by a starting
index. In the second one we shall allow arbitrary enlargements that
leave all sums of two different entries unchanged.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

def pp (i k : ℕ) : ℕ :=
  17 * (32^(4*((i+2)^2+i+2)+2) + 32^(4*((i+2)^2+k)+3))

def offs (t : ℕ) : ℕ := 17 * 32^(4*t+1)+1

def P (n : ℕ) : Prop := ∃ i k, k ≤ i+1 ∧ n = pp i k

def source (N n : ℕ) : Prop := ∃ i k, N ≤ i ∧ k ≤ i+1 ∧ n = pp i k

def Fill (b n : ℕ) : Prop := 0 < n ∧
  (n%17 = (b*4)%17 ∨ n%17 = (b*6)%17 ∨ n%17 = (b*9)%17 ∨
   n%17 = (b*10)%17 ∨ n%17 = (b*12)%17 ∨ n%17 = (b*14)%17)

def family (N : ℕ) (Q : ℕ → Prop) := basis (source N) Q (fun _ => False) (fun _ => False)

end Erdos338.Four.Pair.Shift
