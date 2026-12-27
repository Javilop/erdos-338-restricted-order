import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

namespace Erdos338.Binary.Sphere
set_option autoImplicit false

/- A common integral lift of an entire sphere modulo an odd number.
   A finite-ring idempotent picks the second coordinate sign simultaneously
   at all prime powers. Two unnormalised reflections then suffice. -/

variable {R : Type*} [CommRing R]

lemma power_idem [Finite R] (x : R) :
    ∃ n : ℕ, x^(n+1) * x^(n+1) = x^(n+1) := by
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x^i)
  have ex : ∃ k d : ℕ, 0 < d ∧ x^k * x^d = x^k := by
    rcases lt_or_gt_of_ne h with h|h
    · refine ⟨i,j-i,by omega,?_⟩
      rw [← pow_add, Nat.add_sub_of_le h.le]
      exact e.symm
    · refine ⟨j,i-j,by omega,?_⟩
      rw [← pow_add, Nat.add_sub_of_le h.le]
      exact e
  obtain ⟨k,d,hd,per⟩ := ex
  have rep (t : ℕ) : x^k * x^(d*t) = x^k := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, per]
  let m := d * (k+1)
  have le : k+1 ≤ m := Nat.le_mul_of_pos_left _ hd
  refine ⟨m-1, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  calc
    _ = x^(m-k) * (x^k * x^m) := by rw [← mul_assoc, ← pow_add x (m-k) k, Nat.sub_add_cancel (by omega : k ≤ m)]
    _ = x^m := by rw [show x^k * x^m = x^k from rep (k+1), ← pow_add, Nat.sub_add_cancel (by omega : k ≤ m)]

lemma sign [Finite R] (two : IsUnit (2 : R)) (z : R) :
    ∃ k : R, k^2 = 1 ∧ IsUnit (1 + k*z) := by
  obtain ⟨n,h⟩ := power_idem (1+z)
  let e := (1+z)^(n+1)
  change e * e = e at h
  let w := 1 + (2*e - 1)*z
  refine ⟨2*e - 1, by linear_combination 4*h, ?_⟩
  have dx : w ∣ (1+z)^(n+1) := by
    refine ⟨e * (1+z)^n, ?_⟩
    have hh : w*e = e*(1+z) := by unfold w; linear_combination 2*z*h
    change e = _
    rw [← mul_assoc, hh, mul_assoc, ← pow_succ', show (1+z)^(n+1) = e from rfl, h]
  have dy : w ∣ (1-z) := by
    have he : w ∣ e := dx
    have hw : w ∣ w - 2*z*e := dvd_sub (dvd_refl w) (dvd_mul_of_dvd_right he (2*z))
    convert hw using 1
    unfold w
    ring
  obtain ⟨b,hb⟩ := two.exists_left_inv
  have co : IsCoprime (1+z) (1-z) := ⟨b,b, by linear_combination hb⟩
  exact co.pow_left.isUnit_of_dvd' dx dy

abbrev Vec (S : Type*) := Fin 4 → S

def q (v : Vec R) : R := ∑ i, v i ^ 2
def dot (u v : Vec R) : R := ∑ i, u i * v i
def mirror (z v : Vec R) : Vec R := fun i => 2 * dot z v * z i - q z * v i

lemma scale_q (c : R) (v : Vec R) : q (fun i => c * v i) = c^2 * q v := by
  simp [q, mul_pow, Finset.mul_sum]

lemma mirror_q (z v : Vec R) : q (mirror z v) = (q z)^2 * q v := by
  calc
    _ = (2 * dot z v)^2 * q z - (4 * dot z v * q z) * dot z v + (q z)^2 * q v := by
      suffices h : (∑ i, (mirror z v i)^2) =
          (2 * dot z v)^2 * (∑ i, z i^2) - (4 * dot z v * q z) * (∑ i, z i * v i) +
          (q z)^2 * (∑ i, v i^2) from h
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold mirror
      ring
    _ = _ := by ring

lemma mirror_mod (u v : Vec R) (hu : q u = 1) (hv : q v = 1) :
    mirror (u+v) u = fun i => q (u+v) * v i := by
  have id : 2 * dot (u+v) u = q (u+v) := by
    unfold q at hu hv ⊢
    simp only [dot, Pi.add_apply, Fin.sum_univ_four] at hu hv ⊢
    linear_combination hu - hv
  funext i
  simp only [mirror, id, Pi.add_apply]
  ring

variable {m : ℕ}

def red (m : ℕ) (u : Vec ℤ) : Vec (ZMod m) := fun i => u i

lemma cast_q (u : Vec ℤ) : ((q u : ℤ) : ZMod m) = q (red m u) := by
  simp [q, red]

lemma cast_mirror (z u : Vec ℤ) :
    red m (mirror z u) = mirror (red m z) (red m u) := by
  funext i
  simp [red, mirror, q, dot]

def Lifts (r : Vec (ZMod m)) : Prop :=
  ∃ (s : ℤ) (x : Vec ℤ), (s : ZMod m) = 1 ∧ q x = s^2 ∧ red m x = r

lemma step {u v : Vec (ZMod m)} (hu : q u = 1) (hv : q v = 1)
    (good : IsUnit (q (u+v))) (base : Lifts u) : Lifts v := by
  obtain ⟨s,x,hs,hq,hx⟩ := base
  obtain ⟨b,hb⟩ := good.exists_left_inv
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective b
  let z : Vec ℤ := fun i => ((u+v) i).cast
  have hz : red m z = u+v := by funext i; exact ZMod.intCast_zmod_cast _
  refine ⟨k * q z * s, fun i => k * mirror z x i, ?_, ?_, ?_⟩
  · rw [Int.cast_mul, Int.cast_mul, cast_q, hs, hk, hz, hb, mul_one]
  · rw [scale_q, mirror_q, hq]; ring
  · have eq : red m (mirror z x) = fun i => q (u+v) * v i := by
      rw [cast_mirror, hz, hx, mirror_mod u v hu hv]
    funext i
    change ((k * mirror z x i : ℤ) : ZMod m) = v i
    rw [Int.cast_mul, hk]
    change b * red m (mirror z x) i = v i
    rw [eq]
    exact (mul_assoc b (q (u+v)) (v i)).symm.trans (by rw [hb, one_mul])

def axis (i : Fin 4) : Vec R := fun j => if i = j then 1 else 0

lemma axis_q (i : Fin 4) : q (axis i : Vec R) = 1 := by
  simp [q, axis]

lemma lift_one [NeZero m] (two : IsUnit (2 : ZMod m)) (v : Vec (ZMod m))
    (hv : q v = 1) : Lifts v := by
  let e : Vec (ZMod m) := axis 0
  have he : q e = 1 := axis_q _
  have start : Lifts e := by
    refine ⟨1, axis 0, by simp, by simp [axis_q], ?_⟩
    funext i
    simp [e, red, axis]
  obtain ⟨k, hk, h⟩ := sign two (v 1)
  let w : Vec (ZMod m) := fun i => k * axis 1 i
  have hw : q w = 1 := by unfold w; rw [scale_q, axis_q, hk, mul_one]
  have first : IsUnit (q (e+w)) := by
    have eq : q (e+w) = 2 := by
      norm_num [e, w, q, axis, Fin.sum_univ_four, hk]
    rwa [eq]
  have last : IsUnit (q (w+v)) := by
    have eq : q (w+v) = 2*(1+k*v 1) := by
      norm_num [w, q, axis, Fin.sum_univ_four] at hv ⊢
      linear_combination hv + hk
    rw [eq]
    exact two.mul h
  exact step hw hv last (step he hw first start)

/-- Multiplying the finitely many denominators gives a single radius,
    chosen before the residue of the eventual target is known. -/
theorem common_radius [NeZero m] (two : IsUnit (2 : ZMod m)) :
    ∃ S : ℤ, (S : ZMod m) = 1 ∧ ∀ r : Vec (ZMod m), q r = 1 →
      ∃ y : Vec ℤ, q y = S^2 ∧ red m y = r := by
  classical
  let T := {v : Vec (ZMod m) // q v = 1}
  have ready (v : T) : Lifts v.val := lift_one two _ v.property
  unfold Lifts at ready
  choose s x hs hq hx using ready
  have prod (t : Finset T) : ((∏ v ∈ t, s v : ℤ) : ZMod m) = 1 := by
    simp [hs]
  refine ⟨∏ v : T, s v, prod _, ?_⟩
  intro r hr
  let v : T := ⟨r, hr⟩
  let k := ∏ w ∈ Finset.univ.erase v, s w
  refine ⟨fun i => k * x v i, ?_, ?_⟩
  · rw [scale_q, hq, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ v)]
    change k ^ 2 * s v ^ 2 = (s v * k)^2
    ring
  · funext i
    change ((k * x v i : ℤ) : ZMod m) = r i
    have hk : (k : ZMod m) = 1 := prod _
    rw [Int.cast_mul, hk, one_mul]
    exact congrFun (hx v) i

end Erdos338.Binary.Sphere
