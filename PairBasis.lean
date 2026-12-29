import PairData

/-!
The four input sets control two columns of omitted multiples, a set of
additional tags and the column used by a pair of different extra tags.
Every one of these sets can be read by single membership queries.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
noncomputable section

def pairs (P : ℕ → Prop) (s : ℕ) : Prop :=
  ∃ x y, P x ∧ P y ∧ x ≠ y ∧ x + y = s

def line (n : ℕ) := 120 * n + 14

def column (P Q W : ℕ → Prop) (b : ℕ) : Prop :=
  0 < b ∧ b%40 ≠ 31 ∧ b%40 ≠ 33 ∧ b%40 ≠ 34 ∧
  (b%40 = 0 → ¬ P (b/40)) ∧ (b%40 = 1 → 40 ≤ b → ¬ Q (b/40)) ∧
  (b%40 = 3 → b < 40) ∧ (b%40 = 24 → W (b/40))

def basis (P Q E W : ℕ → Prop) : Set ℕ :=
  {a | a = 1 ∨ a = 4 ∨ a = 10 ∨
    (∃ t, E t ∧ a = 120*t + 31) ∨ (∃ b, column P Q W b ∧ a = 3*b)}

def Word (E W : ℕ → Prop) (n t : ℕ) : Prop :=
  ∃ u v, E t ∧ E u ∧ t < u ∧ W v ∧ n = 1+t+u+v

end
end Erdos338.Four.Pair
