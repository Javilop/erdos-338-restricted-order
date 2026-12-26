/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Four

/-!
Independent comparison with FormalConjectures/ErdosProblems/338.lean.
Source for the four order definitions and the question (attributes omitted):
google-deepmind/formal-conjectures at 1076d77b36b87e3b467fa87052a97951773191e9.
Source for the proposed answer, its five definitions and two tests:
Javilop/formal-conjectures at 1ee2cce4629e2c6152d62e4788f38af396ea4539.
The proposal is a fork, not a change to the upstream catalogue.
This copy uses a separate namespace and a kernel-checked proof.
-/
namespace CrossRead338
open Filter
set_option autoImplicit false

def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

noncomputable def basisOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)

noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

/-- `n` is a sum of at most $h$ distinct elements of $A$. -/
def IsDistinctSum (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ ∑ x ∈ S, x = n

/-- `n` is a sum of at most $h$ positive elements of $A$ in which some element is repeated. -/
def IsRepeatedSum (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ R : Multiset ℕ, (∀ a ∈ R, a ∈ A ∧ 0 < a) ∧ R.card ≤ h ∧ ¬ R.Nodup ∧ R.sum = n

/-- The values $u$ and $v$ are joined by $x_0, \dots, x_{m-1}$ if $u + v = x_i + x_j$ for some
$i < j < m$. -/
def PairSumJoined (x : ℕ → ℕ) (m u v : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = u + v

/-- There are four values $a < b < c < d$, each a sum of at most $h$ distinct elements of $A$, that
are pairwise joined by $x_0, \dots, x_{m-1}$. -/
def HasJoinedFour (A : Set ℕ) (h : ℕ) (x : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
    IsDistinctSum A h a ∧ IsDistinctSum A h b ∧ IsDistinctSum A h c ∧ IsDistinctSum A h d ∧
    PairSumJoined x m a b ∧ PairSumJoined x m a c ∧ PairSumJoined x m b c ∧
    PairSumJoined x m a d ∧ PairSumJoined x m b d ∧ PairSumJoined x m c d

/-- Some $m$ has the following property. For every increasing sequence $x$ whose first $m$ terms
are sums of at most $h$ positive elements of $A$ with a repeated element, four values are pairwise
joined by $x_0, \dots, x_{m-1}$. The terms of $x$ from index $m$ on play no role. -/
def FourCliqueTest (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, IsRepeatedSum A h (x i)) → HasJoinedFour A h x m

/-- $2 = 1 + 1$ is a sum of two positive elements of $\{1\}$ with a repeated element. -/
theorem isRepeatedSum_one_two : IsRepeatedSum {1} 2 2 :=
  ⟨{1, 1}, by simp, by simp, by simp, by simp⟩

/-- The empty sum shows that $0$ is a sum of at most $h$ distinct elements of any set. -/
theorem isDistinctSum_zero (A : Set ℕ) (h : ℕ) : IsDistinctSum A h 0 :=
  ⟨∅, by simp, by simp, by simp⟩

/-- With $h$ the order of $A$, the test `Erdos338.FourCliqueTest A h` holds. -/
def erdos_338.variants.eq_order.answer (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ FourCliqueTest A h

theorem same_HasOrder : HasOrder = Erdos338.HasOrder := rfl
theorem same_HasRestrictedOrder : HasRestrictedOrder = Erdos338.HasRestrictedOrder := rfl
theorem same_basisOrder : basisOrder = Erdos338.basisOrder := rfl
theorem same_restrictedOrder : restrictedOrder = Erdos338.restrictedOrder := rfl

theorem same_answer : erdos_338.variants.eq_order.answer = Erdos338.Four.answer := rfl

theorem erdos_338.variants.eq_order :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) →
      (restrictedOrder A = basisOrder A ↔ erdos_338.variants.eq_order.answer A) := by
  exact Erdos338.Four.eq_order

end CrossRead338
