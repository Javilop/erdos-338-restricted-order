import Four
import ClassicalSquares
import TriangleOrders

/-! Explicit graph certificates for the positive examples of Remark 3(iii). -/
set_option autoImplicit false
namespace Erdos338.Four
open Overlap Shadow
open scoped Classical
noncomputable section

def tower (i : ℕ) := 2*4^(2*i)

theorem tower_gap (i j : ℕ) (p : i < j) : 4*tower i < tower j := by
  have cmp : (4:ℕ)^(2*i+2) ≤ 4^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at cmp
  have pos : 0 < (4:ℕ)^(2*i) := Nat.pow_pos (by decide)
  unfold tower
  omega

theorem tower_repeated (i : ℕ) : collision squares 4 (tower i) := by
  let t := (4:ℕ)^(2*i)
  have p : 0 < t := Nat.pow_pos (by decide)
  have s : t ∈ squares :=
    ⟨4^i,Nat.pow_pos (by decide),by dsimp [t]; rw [Nat.mul_comm, pow_mul]⟩
  refine ⟨{t,t},?_,by simp,by simp,?_⟩
  · intro a ha
    have e : a = t := by simpa using ha
    exact e.symm ▸ (show t ∈ squares ∧ 0 < t from ⟨s,p⟩)
  · simp [tower,t,two_mul]

theorem tower_missing (i : ℕ) : tower i ∉ resSumset squares 4 := by
  rintro ⟨S,sub,sz,eq⟩
  have mem : ∀ a ∈ squares, Cone a := by
    rintro a ⟨r,_,rfl⟩
    exact square r
  have w := pad_word (A:=squares) (h:=4) (u:=S.val) (fun a z => sub a z) sz
  have count := forced_count mem w (2*i)
    ((pad_sum 4 S.val).trans ((Finset.sum_val S).trans eq))
  have p : 0 < (4:ℕ)^(2*i) := Nat.pow_pos (by decide)
  exact pad_unmarked (D:={(4:ℕ)^(2*i)}) (fun e => (ne_of_lt p) (Set.mem_singleton_iff.mp e)) 4 S
    ⟨_,Set.mem_singleton _,by rw [count]; decide⟩

theorem no_four (m : ℕ) : ¬ tetrahedron squares 4 tower m := by
  rintro ⟨a,b,c,d,ab,bc,cd,_,_,_,good,u,v,w,p,q,r⟩
  obtain ⟨i,_,e⟩ := recover tower_gap ab bc cd u v w p q r
  exact tower_missing i (e.symm ▸ good)

theorem squares_fail : ¬ test squares 4 := by
  rintro ⟨m,law⟩
  have inc : StrictMono tower := fun i j p => by have := tower_gap i j p; omega
  exact no_four m (law tower inc (fun i _ => tower_repeated i))

private theorem choose_four {A : Set ℕ} {x : ℕ → ℕ} {i j l w : ℕ} (inc : StrictMono x)
    (ij : i < j) (jl : j < l) (lw : l < w) (wm : w < 84)
    (a : x i ∈ resSumset A 3) (b : x j ∈ resSumset A 3)
    (c : x l ∈ resSumset A 3) (d : x w ∈ resSumset A 3) :
    tetrahedron A 3 x 84 :=
  ⟨x i,x j,x l,x w,inc ij,inc jl,inc lw,a,b,c,d,
    ⟨_,_,ij,by omega,rfl⟩,⟨_,_,ij.trans jl,by omega,rfl⟩,⟨_,_,jl,by omega,rfl⟩,
    ⟨_,_,(ij.trans jl).trans lw,wm,rfl⟩,⟨_,_,jl.trans lw,wm,rfl⟩,⟨_,_,lw,wm,rfl⟩⟩

/-- Under the external pair hypothesis, 84 input totals suffice even without
checking that they are collisions. No location of the possible exception is used. -/
theorem triangles_84 (hk : halterKochPair) {A : Set ℕ} (inc : positiveTriangles ⊆ A)
    (x : ℕ → ℕ) (hx : StrictMono x) : tetrahedron A 3 x 84 := by
  let G := fun i => x i ∈ resSumset A 3
  have pair (i j : ℕ) (p : 79 ≤ i) (q : 79 ≤ j) (ne : i ≠ j) : G i ∨ G j :=
    two_lifts hk inc (p.trans (hx.id_le i)) (q.trans (hx.id_le j)) (hx.injective.ne ne)
  have alt (i j : ℕ) (p : 79 ≤ i) (q : 79 ≤ j) (ne : i ≠ j) (bad : ¬ G i) : G j :=
    (pair i j p q ne).resolve_left bad
  by_cases a : G 79
  · by_cases b : G 80
    · by_cases c : G 81
      · rcases pair 82 83 (by decide) (by decide) (by decide) with d|e
        · exact choose_four hx (by decide) (by decide) (by decide) (by decide) a b c d
        · exact choose_four hx (by decide) (by decide) (by decide) (by decide) a b c e
      · have d := alt 81 82 (by decide) (by decide) (by decide) c
        have e := alt 81 83 (by decide) (by decide) (by decide) c
        exact choose_four hx (by decide) (by decide) (by decide) (by decide) a b d e
    · have c := alt 80 81 (by decide) (by decide) (by decide) b
      have d := alt 80 82 (by decide) (by decide) (by decide) b
      have e := alt 80 83 (by decide) (by decide) (by decide) b
      exact choose_four hx (by decide) (by decide) (by decide) (by decide) a c d e
  · have b := alt 79 80 (by decide) (by decide) (by decide) a
    have c := alt 79 81 (by decide) (by decide) (by decide) a
    have d := alt 79 82 (by decide) (by decide) (by decide) a
    have e := alt 79 83 (by decide) (by decide) (by decide) a
    exact choose_four hx (by decide) (by decide) (by decide) (by decide) b c d e

theorem triangles_pass_test (hk : halterKochPair) : test positiveTriangles 3 :=
  ⟨84,fun x inc _ => triangles_84 hk (Set.Subset.refl _) x inc⟩

theorem squares_verdict : basisOrder squares = 4 ∧ ¬ test squares 4 ∧
    4 < restrictedOrder squares :=
  ⟨classical_squares.1,squares_fail,classical_squares.2.1⟩

theorem triangles_verdict (hk : halterKochPair) :
    basisOrder positiveTriangles = 3 ∧ test positiveTriangles 3 ∧
    restrictedOrder positiveTriangles = 3 :=
  ⟨(triangular_orders hk).1,triangles_pass_test hk,(triangular_orders hk).2.1⟩

end
end Erdos338.Four
