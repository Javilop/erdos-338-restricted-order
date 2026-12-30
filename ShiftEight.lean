import ShiftData

/-!
A finite obstruction at eight labels. The six edge weights of a proposed
four-clique form three opposite pairs with one common total. Testing only
the two smallest weights and one adjacent weight suffices to recover the
least vertex, which is always among the first five labels.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift.Eight

def T (i : ℕ) : ℕ := 32^(64+4*i)

def x : ℕ → ℕ
  | 0 => 2
  | 1 => line (pp 0 0)
  | 2 => line (pp 0 1)
  | 3 => line (pp 1 0)
  | 4 => line (pp 1 1)
  | i+5 => 360 * T i + 18

theorem strict : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|_|_|_|i)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change 360 * T i + 18 < 360 * T (i+1) + 18
    have step : T i < T (i+1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega

theorem growth (i : ℕ) : 5*x (i+4) < x (i+5) := by
  cases i with
  | zero => decide +kernel
  | succ i =>
    change 5*(360*T i+18) < 360*T (i+1)+18
    have step : 32^(64+4*i+1) ≤ 32^(64+4*(i+1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at step
    have pos : 0 < 32^(64+4*i) := Nat.pow_pos (by decide)
    unfold T
    omega

private def weights : List ℕ :=
  (List.range 8).flatMap fun j =>
    (List.range j).map fun i => x i + x j

private theorem mem {a b : ℕ} (e : edge x 8 a b) : a+b ∈ weights := by
  obtain ⟨i,j,hij,hj,he⟩ := e
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,
    List.mem_map.mpr ⟨i,List.mem_range.mpr hij,he⟩⟩

/-- Write u=a+b, z=c+d, v=a+c, w=b+c for a<b<c<d. Then u<v<w,
v+w<u+z, w≤u+v and both complementary weights occur. -/
private def check (u z : ℕ) : Bool :=
  if u < z then
    weights.all fun v =>
      if u < v ∧ v+v < u+z ∧ weights.contains (u+z-v) then
        weights.all fun w =>
          if v < w ∧ v+w < u+z ∧ w ≤ u+v ∧ weights.contains (u+z-w) then
            (List.range 5).any fun i => 2*x i+w == u+v
          else true
      else true
  else true

private theorem verified : (weights.all fun u => weights.all (check u)) = true := by
  decide +kernel

/-- The order inequalities and the complementary edges place a genuine
clique inside the finite check, without any condition on its vertices. -/
theorem least {a b c d : ℕ} (ab : a < b) (bc : b < c) (cd : c < d)
    (eab : edge x 8 a b) (eac : edge x 8 a c) (ebc : edge x 8 b c)
    (ead : edge x 8 a d) (ebd : edge x 8 b d) (ecd : edge x 8 c d) :
    ∃ i < 5, x i = a := by
  have good := List.all_eq_true.mp (List.all_eq_true.mp verified _ (mem eab)) _ (mem ecd)
  have hc : weights.contains (a+b+(c+d)-(a+c)) = true := by
    rw [show a+b+(c+d)-(a+c) = b+d by omega]
    exact List.contains_iff_mem.mpr (mem ebd)
  have hd : weights.contains (a+b+(c+d)-(b+c)) = true := by
    rw [show a+b+(c+d)-(b+c) = a+d by omega]
    exact List.contains_iff_mem.mpr (mem ead)
  rw [check, ite_eq_left (show a+b < c+d by omega)] at good
  have middle := List.all_eq_true.mp good _ (mem eac)
  rw [ite_eq_left (And.intro (by omega) (And.intro (by omega) hc))] at middle
  have last := List.all_eq_true.mp middle _ (mem ebc)
  rw [ite_eq_left (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) hd)))] at last
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp last
  have eq := beq_iff_eq.mp he
  exact ⟨i,List.mem_range.mp hi,by omega⟩

theorem exclude {A : Set ℕ} (miss : ∀ i < 5, x i ∉ resSumset A 3) :
    ¬ tetrahedron A 3 x 8 := by
  rintro ⟨a,b,c,d,ab,bc,cd,va,_,_,_,eab,eac,ebc,ead,ebd,ecd⟩
  obtain ⟨i,hi,he⟩ := least ab bc cd eab eac ebc ead ebd ecd
  exact miss i hi (he.symm ▸ va)

end Erdos338.Four.Pair.Shift.Eight
