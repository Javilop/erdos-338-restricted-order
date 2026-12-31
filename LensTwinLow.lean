import LensTwinData

/-! Exact collision failures for both finite examples and two small obstructions
to the four-vertex test. All finite checks are reduced in the kernel. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens.Twin
variable {e i n : ℕ}

private theorem zero_bad (e : ℕ) : row 0 ∉ resSumset (A e) 3 := by
  rintro ⟨s,sub,_,total⟩
  have small : s ⊆ ({1} : Finset ℕ) := by
    intro x hx
    have le : x ≤ ∑ j ∈ s, j :=
      Finset.single_le_sum (f:=fun j : ℕ => j) (fun _ _ => Nat.zero_le _) hx
    rw [total] at le
    unfold row at le
    apply Finset.mem_singleton.mpr
    rcases sub x hx with h|h|h|⟨b,hb,h⟩ <;> try omega
    have := hb.1
    omega
  rcases Finset.subset_singleton_iff.mp small with rfl|rfl <;> simp [row] at total

private theorem hit (hh : ¬ holes e i) : collision (A e) 3 (row i) := by
  have one : 1 ∈ A e := Or.inl rfl
  by_cases zero : i = 0
  · subst i
    exact ⟨{1,1},by simp [one],by simp,by simp,rfl⟩
  have hi := Nat.pos_of_ne_zero zero
  have mem : 600*i ∈ A e := center_mem hi hh
  have pos : 0 < 600*i := by omega
  exact ⟨{1,1,600*i},by simp [one,mem,pos],by simp,by simp,by simp [row]; omega⟩

private theorem base_iff : i ∈ basePoints ↔ i = 0 ∨ P i := by
  change i ∈ 0 :: basePoints.tail ↔ i = 0 ∨ i ∈ basePoints.tail
  exact List.mem_cons

private theorem base_bad (small : e ≤ 1) (mem : i ∈ basePoints) :
    row i ∉ resSumset (A e) 3 := by
  rcases base_iff.mp mem with rfl|p
  · exact zero_bad e
  exact fails (cols e small) p p

/-- The two bases have the same five missing collision labels. -/
theorem failure_iff (small : e ≤ 1) :
    (collision (A e) 3 n ∧ n ∉ resSumset (A e) 3) ↔
      ∃ i ∈ basePoints, n = row i := by
  constructor
  · rintro ⟨h,miss⟩
    rcases route (cols e small) h with good | ⟨i,p,eq⟩
    · exact (miss good).elim
    exact ⟨i,base_iff.mpr p,eq⟩
  · rintro ⟨i,mem,rfl⟩
    refine ⟨hit ?_,base_bad small mem⟩
    rcases base_iff.mp mem with rfl|p
    · exact (cols e small).h0
    exact (cols e small).ph i p

theorem same : ∀ n, (collision (A 1) 3 n ∧ n ∉ resSumset (A 1) 3) ↔
    (collision (A 0) 3 n ∧ n ∉ resSumset (A 0) 3) := by
  intro n
  exact (failure_iff (by decide : 1 ≤ 1)).trans (failure_iff (by decide : 0 ≤ 1)).symm

/- The two challenges share the same last three addresses. -/
private def tailAddress (i : ℕ) := 32^(12+4*i)

private def short : ℕ → ℕ
  | 0 => 0
  | 1 => 1099511627808
  | 2 => 1099511660544
  | i+3 => tailAddress i

private def long : ℕ → ℕ
  | 0 => 0
  | 1 => 1099511627808
  | 2 => 1099511660544
  | 3 => 1099545182208
  | 4 => 1133871366144
  | i+5 => tailAddress i

private theorem grows (i : ℕ) : row (tailAddress i) < row (tailAddress (i+1)) := by
  have step : tailAddress i < tailAddress (i+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  unfold row
  omega

private theorem short_inc : StrictMono (row ∘ short) := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|_|i)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact grows i

private theorem long_inc : StrictMono (row ∘ long) := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|_|_|_|i)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact grows i

private def weights (x : ℕ → ℕ) (m : ℕ) : List ℕ :=
  (List.range m).flatMap fun j =>
    (List.range j).map fun i => x i + x j

private theorem mem {x : ℕ → ℕ} {a b m : ℕ} (h : edge x m a b) :
    a+b ∈ weights x m := by
  obtain ⟨i,j,hij,hj,he⟩ := h
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,
    List.mem_map.mpr ⟨i,List.mem_range.mpr hij,he⟩⟩

/-- For a<b<c<d, try u=a+b, z=c+d, v=a+c, w=b+c. The smallest
vertex equals (u+v-w)/2 and both remaining complementary weights occur. -/
private def check (ws bad : List ℕ) (u z : ℕ) : Bool :=
  if u < z then
    ws.all fun v =>
      if u < v ∧ v+v < u+z ∧ ws.contains (u+z-v) then
        ws.all fun w =>
          if v < w ∧ v+w < u+z ∧ w ≤ u+v ∧ ws.contains (u+z-w) then
            bad.any fun k => 2 * row k + w == u+v
          else true
      else true
  else true

private def verified (ws bad : List ℕ) : Prop :=
  (ws.all fun u => ws.all (check ws bad u)) = true

private theorem exclude {x : ℕ → ℕ} {m : ℕ} {bad : List ℕ}
    (ok : verified (weights x m) bad)
    (miss : ∀ i ∈ bad, row i ∉ resSumset (A e) 3) : ¬ tetrahedron (A e) 3 x m := by
  rintro ⟨a,b,c,d,ab,bc,cd,va,_,_,_,eab,eac,ebc,ead,ebd,ecd⟩
  unfold verified at ok
  have good := List.all_eq_true.mp (List.all_eq_true.mp ok _ (mem eab)) _ (mem ecd)
  have hc : (weights x m).contains (a+b+(c+d)-(a+c)) = true := by
    rw [show a+b+(c+d)-(a+c) = b+d by omega]
    exact List.contains_iff_mem.mpr (mem ebd)
  have hd : (weights x m).contains (a+b+(c+d)-(b+c)) = true := by
    rw [show a+b+(c+d)-(b+c) = a+d by omega]
    exact List.contains_iff_mem.mpr (mem ead)
  rw [check, ite_eq_left (show a+b < c+d by omega)] at good
  have middle := List.all_eq_true.mp good _ (mem eac)
  rw [ite_eq_left (And.intro (by omega) (And.intro (by omega) hc))] at middle
  have last := List.all_eq_true.mp middle _ (mem ebc)
  rw [ite_eq_left (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) hd)))] at last
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp last
  have eq := beq_iff_eq.mp he
  have ae : a = row i := by omega
  exact miss i hi (ae ▸ va)

private theorem short_ok : verified (weights (row ∘ short) 6) basePoints := by
  unfold verified
  decide +kernel

private theorem long_ok : verified (weights (row ∘ long) 8) (basePoints ++ centres) := by
  unfold verified
  decide +kernel

theorem low : (¬sizeWorks 1 6) ∧ (¬sizeWorks 0 8) := by
  constructor
  · intro test
    have free : ∀ i ∈ List.range 6, ¬ holes 1 (short i) := by
      unfold holes
      decide +kernel
    have clique := test _ short_inc (fun i hi => hit (free i (List.mem_range.mpr hi)))
    exact exclude short_ok (fun _ p => base_bad (by decide : 1 ≤ 1) p) clique
  · intro test
    have free : ∀ i ∈ List.range 8, ¬ holes 0 (long i) := by
      unfold holes
      decide +kernel
    have clique := test _ long_inc (fun i hi => hit (free i (List.mem_range.mpr hi)))
    refine exclude long_ok ?_ clique
    intro i hi
    rcases List.mem_append.mp hi with p|h
    · exact base_bad (by decide) p
    have hole : holes 0 i := List.mem_map.mpr ⟨i,h,rfl⟩
    exact hole_bad (cols 0 (by decide)) hole

end Erdos338.Four.Lens.Twin
