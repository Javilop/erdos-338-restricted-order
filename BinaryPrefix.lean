import BinaryReduction
import BinaryRecognize
import BinaryQueries

/-!
The four-row order table is the only mathematical hypothesis beyond the
input family. It contains no observations of an initial segment. The finite
recognition and the reduction of forms do not depend on the table.
-/

namespace Erdos338.Binary
set_option autoImplicit false

def Family (A : Set ℕ) : Prop :=
  ∃ a b c : ℤ, Positive a b c ∧ Primitive a b c ∧ A = values a b c

def three : List (ℤ × ℤ × ℤ) := [(1,0,1), (1,1,2), (1,0,2)]

/-- The arithmetic input from the second theorem of the paper. -/
def table (a b c : ℤ) : ℕ∞ × ℕ∞ :=
  if (a,b,c) ∈ seven then (2,3)
  else if (a,b,c) ∈ three then (2,2)
  else if 32 ∣ 4*a*c-b^2 then (4,4)
  else (3,3)

def Classification : Prop :=
  ∀ a b c : ℤ, Reduced a b c → Primitive a b c →
    (basisOrder (values a b c), restrictedOrder (values a b c)) = table a b c

theorem reduced_rep {A : Set ℕ} (h : Family A) :
    ∃ a b c : ℤ, Reduced a b c ∧ Primitive a b c ∧ A = values a b c := by
  obtain ⟨a,b,c,pos,prim,rfl⟩ := h
  exact reduction pos prim

theorem two_ne_three : (2 : ℕ∞) ≠ 3 := by decide

/-- A test solely on the set. Neither a presentation of A nor a promise
    about a numerical order is supplied to the test. -/
theorem prefix_iff (T : Classification) {A : Set ℕ} (h : Family A) :
    basisOrder A ≠ restrictedOrder A ↔ initial A 11 ∈ rows := by
  obtain ⟨a,b,c,r,p,rfl⟩ := reduced_rep h
  rw [recognize r]
  have e := T a b c r p
  unfold table at e
  by_cases s : (a,b,c) ∈ seven
  · rw [ite_eq_left s,Prod.mk.injEq] at e
    rw [e.1,e.2]
    exact iff_of_true two_ne_three s
  rw [ite_eq_right s] at e
  have E : basisOrder (values a b c) = restrictedOrder (values a b c) := by
    split_ifs at e <;> rw [Prod.mk.injEq] at e <;> exact e.1.trans e.2.symm
  exact iff_of_false (not_not.mpr E) s

theorem exceptional_orders (T : Classification) {A : Set ℕ} (h : Family A)
    (test : initial A 11 ∈ rows) : basisOrder A = 2 ∧ restrictedOrder A = 3 := by
  obtain ⟨a,b,c,r,p,rfl⟩ := reduced_rep h
  have e := T a b c r p
  rwa [table,ite_eq_left ((recognize r).mp test),Prod.mk.injEq] at e

theorem primitive_one (b c : ℤ) : Primitive 1 b c := by
  intro d hd h _ _
  exact Int.eq_one_of_dvd_one hd.le h

theorem sharp_witnesses :
    Family (values 1 0 10) ∧ Family (values 1 1 10) ∧
    initial (values 1 0 10) 10 = initial (values 1 1 10) 10 ∧
    initial (values 1 0 10) 11 ∈ rows ∧ initial (values 1 1 10) 11 ∉ rows := by
  have r : Reduced 1 0 10 := by unfold Reduced; decide
  have s : Reduced 1 1 10 := by unfold Reduced; decide
  refine ⟨⟨1,0,10,by unfold Positive; decide,primitive_one _ _,rfl⟩,
    ⟨1,1,10,by unfold Positive; decide,primitive_one _ _,rfl⟩,?_,?_,?_⟩
  · rw [read_box r (by decide),read_box s (by decide),finite_sharp.1,finite_sharp.2.1]
  · rw [recognize r]
    decide
  · rw [recognize s]
    decide

theorem witness_orders (T : Classification) :
    (basisOrder (values 1 0 10), restrictedOrder (values 1 0 10)) = (2,3) ∧
    (basisOrder (values 1 1 10), restrictedOrder (values 1 1 10)) = (3,3) := by
  rw [T 1 0 10 (by unfold Reduced; decide) (primitive_one _ _),
      T 1 1 10 (by unfold Reduced; decide) (primitive_one _ _)]
  decide

theorem shorter_agree {A B : Set ℕ} {m : ℕ} (u : m ≤ 10)
    (p : initial A 10 = initial B 10) : initial A m = initial B m := by
  classical
  unfold initial
  apply List.filter_congr
  intro i hi
  have h : i ≤ 10 := by simp at hi; omega
  have e : i ∈ initial A 10 ↔ i ∈ initial B 10 := by rw [p]
  simp only [mem_initial,h,true_and] at e
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff,decide_eq_true_iff,e])

/-- The order table implies correctness of each smaller set-only classifier. -/
theorem smaller_tests (T : Classification) {A : Set ℕ} (h : Family A) :
    (basisOrder A ≠ restrictedOrder A ↔ Eight A) ∧
    (basisOrder A ≠ restrictedOrder A ↔ Five A) := by
  rw [prefix_iff T h]
  obtain ⟨a,b,c,r,_,rfl⟩ := reduced_rep h
  exact queries r

/-- Even an arbitrary predicate on the ordered list cannot use a shorter
    prefix. This is a lower bound against all decision rules. -/
theorem no_shorter (T : Classification) (m : ℕ) (u : m < 11) :
    ¬ ∃ P : List ℕ → Prop, ∀ A : Set ℕ, Family A →
      (basisOrder A ≠ restrictedOrder A ↔ P (initial A m)) := by
  rintro ⟨P,H⟩
  obtain ⟨x,y,s,t,v⟩ := sharp_witnesses
  have p := (H _ x).mp ((prefix_iff T x).mpr t)
  rw [shorter_agree (by omega : m ≤ 10) s] at p
  exact v ((prefix_iff T y).mp ((H _ y).mpr p))

end Erdos338.Binary
