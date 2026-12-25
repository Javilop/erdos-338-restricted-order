import Petal
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.Nat.ModEq

/-! An alphabet whose leading base-four digits agree within each layer. -/
set_option autoImplicit false
namespace Erdos338.Overlap.Scales
open Finset

/-- In a fixed layer 4^r times an integer not divisible by four,
all normalized labels have one common odd residue modulo eight.
The residue is allowed to vary across layers. Zero is harmless. -/
def Aligned (A : Set ℕ) : Prop :=
  ∀ r : ℕ, ∃ c : ℕ, c%2 = 1 ∧
    ∀ a : ℕ, 4^r * a ∈ A → a%4 = 0 ∨ a%8 = c

/-- View the row after division by 4^r. -/
def Layer (A : Set ℕ) (r : ℕ) (S : Multiset ℕ) : Prop :=
  ∀ a ∈ S, 4^r * a ∈ A

variable {A : Set ℕ} {S : Multiset ℕ} {r : ℕ}

theorem square_division {a n : ℕ} (h : 4^r * a = n^2) : ∃ t : ℕ, a = t^2 := by
  induction r generalizing n with
  | zero => exact ⟨n,by simpa using h⟩
  | succ r ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    have d : n^2 % 2 = 0 := by omega
    rw [Nat.pow_mod] at d
    have even : n = 2*(n/2) := by
      by_cases k : n%2 = 1
      · rw [k] at d
        contradiction
      omega
    rw [even,Nat.mul_pow] at h
    exact ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h)

theorem square_residue (n : ℕ) : n^2 % 4 = 0 ∨ n^2 % 8 = 1 := by
  by_cases e : n%2 = 0
  · left
    rw [Nat.pow_mod]
    rcases (show n%4 = 0 ∨ n%4 = 2 by omega) with f|f <;> rw [f]
  right
  rw [Nat.pow_mod]
  rcases (show n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 by omega) with f|f|f|f <;> rw [f]

theorem square_aligned (sq : ∀ a ∈ A, ∃ n : ℕ, a = n^2) : Aligned A := by
  intro r
  refine ⟨1,rfl,?_⟩
  intro a ha
  obtain ⟨n,h⟩ := sq _ ha
  obtain ⟨t,rfl⟩ := square_division h
  exact square_residue t

/-- Split according to the least base-four digit of each entry. -/
theorem split_layer (ok : Aligned A) (a : Layer A r S) :
    ∃ (c : ℕ) (D U : Multiset ℕ), c%2 = 1 ∧ D + U = S ∧
      (∀ x ∈ D, x%4 = 0) ∧ (∀ x ∈ U, x%8 = c) ∧
      (4^r ∈ A → c = 1) := by
  obtain ⟨c,p,layer⟩ := ok r
  refine ⟨c,_,_,p,Multiset.filter_add_not (fun x => x%4 = 0) S,?_,?_,?_⟩
  · exact fun _ h => (Multiset.mem_filter.mp h).2
  · intro x h
    obtain ⟨u,n⟩ := Multiset.mem_filter.mp h
    exact (layer x (a x u)).resolve_left n
  intro h
  exact ((layer 1 (by simpa using h)).resolve_left (by decide)).symm

theorem uniform_sum {m c : ℕ} (a : ∀ x ∈ S, x%m = c) : S.sum ≡ S.card * c [MOD m] := by
  induction S using Multiset.induction_on with
  | empty => simp [Nat.ModEq]
  | cons x S ih =>
    have h := ih (fun y p => a y (Multiset.mem_cons_of_mem p))
    have s : x ≡ c [MOD m] := by
      rw [← a x (Multiset.mem_cons_self _ _)]
      exact Nat.mod_mod _ _ |>.symm
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul, Nat.add_comm _ c]
    exact s.add h

/-- A carry across one base-four place with four available slots either
normalizes every symbol, or consumes all four slots in the current layer. -/
theorem four_carry (ok : Aligned A) (a : Layer A r S) (size : S.card ≤ 4)
    (div4 : S.sum%4 = 0) :
    (∀ x ∈ S, x%4 = 0) ∨ (S.card = 4 ∧ S.sum%8 = 4 ∧
      ∃ c : ℕ, c%2 = 1 ∧ ∀ x ∈ S, x%8 = c) := by
  obtain ⟨c,D,U,pc,eq,d,u,_⟩ := split_layer ok a
  subst S
  rw [Multiset.card_add] at size
  rw [Multiset.sum_add] at div4
  have zero : D.sum%4 = 0 := by simpa [Nat.ModEq] using uniform_sum d
  have rest := uniform_sum u
  unfold Nat.ModEq at rest
  rcases (show U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 by omega)
    with t|t|t|t|t
  · left
    rwa [Multiset.card_eq_zero.mp t,add_zero]
  · rw [t] at rest
    omega
  · rw [t] at rest
    omega
  · rw [t] at rest
    omega
  right
  rw [Multiset.card_eq_zero.mp (show D.card = 0 by omega),zero_add]
  rw [t] at rest
  exact ⟨t,by omega,c,pc,u⟩

theorem divide_layer (a : Layer A r S) (d : ∀ x ∈ S, x%4 = 0) :
    ∃ T : Multiset ℕ, Layer A (r+1) T ∧ T.card = S.card ∧ S.sum = 4*T.sum ∧
        (S.Nodup → T.Nodup) := by
  have eq (x : ℕ) (h : x ∈ S) : 4*(x/4) = x := by have := d x h; omega
  refine ⟨S.map (· /4),?_,Multiset.card_map _ _,?_,?_⟩
  · intro y h
    obtain ⟨x,p,rfl⟩ := Multiset.mem_map.mp h
    rw [Nat.pow_succ, Nat.mul_assoc, eq x p]
    exact a x p
  · have z := Multiset.sum_map_mul_left (s:=S) (f:=fun i => i/4) (a:=4)
    rw [← z, show S.map (fun x => 4*(x/4)) = S from
      (Multiset.map_congr (f:=fun x => 4*(x/4)) (g:=id) rfl eq).trans (Multiset.map_id S)]
  intro nd
  refine Multiset.Nodup.map_on ?_ nd
  intro x p y q h
  exact (eq x p).symm.trans ((congrArg (4 * ·) h).trans (eq y q))

end Erdos338.Overlap.Scales
