import LensSample
import LensTwinTop
import LensTwinLow

/-! No function of the exact set of missing collision labels can recover
the least number of labels for the four-vertex test, even at order three. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
variable {A : Set ℕ} {k l m : ℕ}

def works (A : Set ℕ) (m : ℕ) : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i < m, collision A 3 (x i)) → tetrahedron A 3 x m

def exactSize (A : Set ℕ) (m : ℕ) : Prop :=
  works A m ∧ ∀ k, works A k → m ≤ k

theorem mono (h : works A k) (kl : k ≤ l) : works A l := by
  intro x inc hits
  have lift {a b : ℕ} (e : edge x k a b) : edge x l a b := by
    obtain ⟨i,j,ij,jk,eq⟩ := e
    exact ⟨i,j,ij,lt_of_lt_of_le jk kl,eq⟩
  obtain ⟨a,b,c,d,ab,bc,cd,va,vb,vc,vd,p,q,r,s,t,u⟩ :=
    h x inc (fun i hi => hits i (lt_of_lt_of_le hi kl))
  exact ⟨a,b,c,d,ab,bc,cd,va,vb,vc,vd,lift p,lift q,lift r,lift s,lift t,lift u⟩

private theorem threshold (win : works A (m+1)) (lose : ¬works A m) :
    exactSize A (m+1) :=
  ⟨win,fun _ h => Nat.lt_of_not_ge (fun le => lose (mono h le))⟩

theorem twins :
    (basisOrder (Twin.A 1) = 3 ∧ restrictedOrder (Twin.A 1) = 3) ∧
    (basisOrder (Twin.A 0) = 3 ∧ restrictedOrder (Twin.A 0) = 3) ∧
    (∀ n, (collision (Twin.A 1) 3 n ∧ n ∉ resSumset (Twin.A 1) 3) ↔
      (collision (Twin.A 0) 3 n ∧ n ∉ resSumset (Twin.A 0) 3)) ∧
    exactSize (Twin.A 1) 7 ∧ exactSize (Twin.A 0) 9 :=
  ⟨Twin.orders _ (by decide),Twin.orders _ (by decide),Twin.same,
   threshold (m:=6) Twin.top.1 Twin.low.1,threshold (m:=8) Twin.top.2 Twin.low.2⟩

/-- An obstruction stated without the construction. -/
theorem no_location_rule :
    ¬∃ f : Set ℕ → ℕ, ∀ B : Set ℕ, basisOrder B = 3 → restrictedOrder B = 3 →
      exactSize B (f {n | collision B 3 n ∧ n ∉ resSumset B 3}) := by
  rintro ⟨f,law⟩
  obtain ⟨⟨a,b⟩,⟨c,d⟩,same,seven,nine⟩ := twins
  have eq : {n | collision (Twin.A 1) 3 n ∧ n ∉ resSumset (Twin.A 1) 3} =
      {n | collision (Twin.A 0) 3 n ∧ n ∉ resSumset (Twin.A 0) 3} := Set.ext same
  have left := law (Twin.A 1) a b
  rw [eq] at left
  exact (by decide : ¬9 ≤ 7) ((nine.2 _ (law (Twin.A 0) c d).1).trans (left.2 _ seven.1))

end Erdos338.Four.Lens
