import Endpoints
import Mathlib.Tactic.Ring

/-! A local obstruction for every set lying in the 2-adic square classes.
No three-square theorem or asymptotic formula is assumed. -/
namespace Erdos338.Shadow
open Multiset Erdos338.Trades Filter

/-- The nonnegative integers that are squares in the 2-adic integers. -/
inductive Cone : ℕ → Prop
  | zero : Cone 0
  | unit {x : ℕ} (hx : x % 8 = 1) : Cone x
  | scale {x : ℕ} (hx : Cone x) : Cone (4*x)

def squares : Set ℕ := {x | ∃ t : ℕ, 0 < t ∧ x = t^2}

theorem square (n : ℕ) : Cone (n^2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · simpa [h0] using Cone.zero
    by_cases he : n%2 = 0
    · have eq : n^2 = 4*((n/2)^2) := by
        have hh : n = 2*(n/2) := by omega
        calc
          n^2 = (2*(n/2))^2 := congrArg (·^2) hh
          _ = 4*((n/2)^2) := by ring
      rw [eq]
      exact Cone.scale (ih _ (by omega))
    · apply Cone.unit
      rw [Nat.pow_mod]
      have h : n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 := by omega
      rcases h with h | h | h | h <;> rw [h]

theorem residues {x : ℕ} (hx : Cone x) :
    x%8 = 0 ∨ x%8 = 1 ∨ x%8 = 4 := by
  cases hx with
  | zero => omega
  | unit h => exact .inr (.inl h)
  | scale h => omega

theorem reduce {x : ℕ} (hx : Cone x) (even : x % 8 ≠ 1) :
    ∃ y, Cone y ∧ x = 4*y := by
  cases hx with
  | zero => exact ⟨0,Cone.zero,rfl⟩
  | unit h => exact False.elim (even h)
  | scale h => exact ⟨_,h,rfl⟩

theorem rigid (k : ℕ) {a b c d : ℕ} (ha : Cone a) (hb : Cone b) (hc : Cone c) (hd : Cone d)
    (tot : a+b+c+d = 2*4^k) : a = 0 ∨ a = 4^k := by
  induction k generalizing a b c d with
  | zero =>
    have := residues ha
    rw [pow_zero] at *
    omega
  | succ k ih =>
    rw [pow_succ] at tot
    have ra := residues ha
    have rb := residues hb
    have rc := residues hc
    have rd := residues hd
    have m : a%8 ≠ 1 ∧ b%8 ≠ 1 ∧ c%8 ≠ 1 ∧ d%8 ≠ 1 := by omega
    obtain ⟨x,hx,rfl⟩ := reduce ha m.1
    obtain ⟨y,hy,rfl⟩ := reduce hb m.2.1
    obtain ⟨z,hz,rfl⟩ := reduce hc m.2.2.1
    obtain ⟨w,hw,rfl⟩ := reduce hd m.2.2.2
    have hh := ih hx hy hz hw (by omega)
    rw [pow_succ]
    omega

theorem three {u : Multiset ℕ} (hc : u.card = 3) : ∃ x y z, u = x ::ₘ y ::ₘ z ::ₘ 0 := by
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero (show u ≠ 0 from fun e => by simp [e] at hc)
  obtain ⟨t,rfl⟩ := exists_cons_of_mem hx
  obtain ⟨y,hy⟩ := exists_mem_of_ne_zero (show t ≠ 0 from fun e => by simp [e] at hc)
  obtain ⟨s,rfl⟩ := exists_cons_of_mem hy
  obtain ⟨z,rfl⟩ := card_eq_one.mp (show s.card = 1 by simpa using hc)
  exact ⟨x,y,z,rfl⟩

theorem in_alphabet {A : Set ℕ} (hi : ∀ a ∈ A, Cone a) {x : ℕ} (hx : x ∈ alphabet A) : Cone x := by
  rcases Set.mem_insert_iff.mp hx with rfl | ha
  · exact Cone.zero
  · exact hi _ ha

theorem forced_value {A : Set ℕ} {u : Multiset ℕ} (hi : ∀ a ∈ A, Cone a)
    (w : Word A 4 u) (k : ℕ) (s : u.sum = 2*4^k) (a : ℕ) (ha : a ∈ u) :
    a = 0 ∨ a = 4^k := by
  have size := w.2
  obtain ⟨b,c,d,e⟩ := three (u:=u.erase a) (by rw [card_erase_of_mem ha, size]; rfl)
  have eq : u = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := (cons_erase ha).symm.trans (by rw [e])
  rw [eq] at w s
  have r := fun x hx => in_alphabet hi (w.1 x hx)
  apply rigid k (r a (by simp)) (r b (by simp)) (r c (by simp)) (r d (by simp))
  simpa [Nat.add_assoc] using s

end Erdos338.Shadow
