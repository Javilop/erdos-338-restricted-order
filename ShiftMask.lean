import ShiftCore
import ShiftOrders

/-!
Extra entries drawn from the first column can be added simultaneously
to the second column.  A mixed pair is absorbed by the six filler
residues.  A pair of new entries uses the matching keys of its cells.
All their restricted pair sums are therefore already present.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {g : Network} {N b n m : ℕ} {D : ℕ → Prop}

def extend (g : Network) (N b : ℕ) (D : ℕ → Prop) (n : ℕ) : Prop :=
  core g N b n ∨ D n

private theorem mixed (hb : 0 < b) (bb : b < 17)
    (hc : core g N b n) (hs : source N m) : pairs (core g N b) (n+m) := by
  obtain ⟨i,k,_,_,rfl⟩ := hs
  have large := pp_large i k
  have zero := pp_mod i k
  have away := core_away hb bb hc
  obtain ⟨x,y,hx,hy,ne,eq⟩ :=
    fill_pair (n:=n + pp i k) hb bb (by omega) (by omega)
  exact ⟨x,y,Or.inl hx,Or.inl hy,ne,eq⟩

/-- Adjoining any set of source points from pairwise touching cells
preserves the full set of sums of distinct entries. -/
theorem extension (hb : 0 < b) (bb : b < 17) (sub : ∀ n, D n → source N n)
    (ok : ∀ i j k l, N ≤ i → N ≤ j → k ≤ i+1 → l ≤ j+1 →
      D (pp i k) → D (pp j l) → Touch g i j) :
    Admissible g N b (extend g N b D) := by
  refine ⟨bb,?_,fun _ h => Or.inl h,?_⟩
  · rintro (hc|hd)
    · exact (Nat.lt_irrefl 0) (core_pos bb hc)
    · exact (Nat.lt_irrefl 0) (source_pos (sub _ hd))
  · funext s
    apply propext
    constructor
    · rintro ⟨x,y,hx,hy,ne,rfl⟩
      rcases hx with cx | dx <;> rcases hy with cy | dy
      · exact ⟨x,y,cx,cy,ne,rfl⟩
      · exact mixed hb bb cx (sub _ dy)
      · rw [Nat.add_comm]
        exact mixed hb bb cy (sub _ dx)
      · obtain ⟨i,k,ni,hk,rfl⟩ := sub _ dx
        obtain ⟨j,l,nj,hl,rfl⟩ := sub _ dy
        exact realised hb bb ni nj hk hl (ok i j k l ni nj hk hl dx dy)
    · rintro ⟨x,y,hx,hy,ne,eq⟩
      exact ⟨x,y,Or.inl hx,Or.inl hy,ne,eq⟩

/-- Conversely even the equality of pair sums alone forces the same
touch condition on all the added source points. -/
theorem extension_touch (hb : 0 < b) (bb : b < 17)
    (fixed : pairs (extend g N b D) = pairs (core g N b)) :
    ∀ i j k l, N ≤ i → N ≤ j → k ≤ i+1 → l ≤ j+1 →
      D (pp i k) → D (pp j l) → Touch g i j := by
  intro i j k l ni nj hk hl dx dy
  by_cases eq : pp i k = pp j l
  · exact Or.inl (locate_cell hk hl eq)
  · exact filtered hb bb fixed i j k l ni nj hk hl
      ⟨_,_,Or.inr dx,Or.inr dy,eq,rfl⟩

/-- On the source every designated failure is an actual missing row. -/
theorem row_failure (hb : 0 < b) (bb : b < 17) (h : source N n) :
    line n ∉ resSumset (family N (extend g N b D)) 3 ↔ D n := by
  have pos := source_pos h
  have zero : n%17 = 0 := by
    obtain ⟨i,k,_,_,rfl⟩ := h
    exact pp_mod i k
  constructor
  · intro fail
    by_contra off
    apply fail
    apply primary pos
    right
    rintro (hc|hd)
    · exact core_away hb bb hc zero
    · exact off hd
  · intro hd
    apply obstruction pos
    refine ⟨h,Or.inr hd,?_⟩
    rintro ⟨_,_,_,falseTag,_⟩
    exact falseTag

/-- This describes every missing total from 3 onwards, including those
outside the distinguished progression. -/
theorem failures (hb : 0 < b) (bb : b < 17) (sub : ∀ n, D n → source N n)
    (hm : 3 ≤ m) :
    m ∉ resSumset (family N (extend g N b D)) 3 ↔ ∃ n, D n ∧ m = line n := by
  constructor
  · intro miss
    rcases rows (source N) (extend g N b D) (fun _ => False) (fun _ => False) m hm
      with hit|⟨n,pos,rfl⟩
    · exact (miss hit).elim
    by_cases h : source N n
    · exact ⟨n,(row_failure hb bb h).mp miss,rfl⟩
    · exact (miss (primary pos (Or.inl h))).elim
  · rintro ⟨n,hd,rfl⟩
    exact (row_failure hb bb (sub n hd)).mpr hd

theorem repeated_line (N : ℕ) (Q : ℕ → Prop) (n : ℕ) :
    collision (family N Q) 3 (line n) := by
  have four : 4 ∈ family N Q := Or.inr (Or.inl rfl)
  have slot : column (source N) Q (fun _ => False) (40*n+2) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega
  have mult : 3*(40*n+2) ∈ family N Q :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨_,slot,rfl⟩)))
  have pos : 0 < 3*(40*n+2) := by omega
  refine ⟨{4,4,3*(40*n+2)},?_,by simp,by simp,?_⟩
  · simp [four,mult,pos]
  · simp [line]
    omega

/-- The basis itself is unchanged below the added indices. -/
theorem same_prefix {M : ℕ} (above : ∀ n, D n → M < n) (hm : m ≤ M) :
    m ∈ family N (extend g N b D) ↔ m ∈ family N (core g N b) := by
  unfold family basis
  simp only [Set.mem_ofPred_eq]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_)))
  apply exists_congr
  intro z
  by_cases eq : m = 3*z
  · have off : ¬ D (z/40) := by
      intro h
      have := above _ h
      omega
    simp only [column,extend,off,or_false]
  · simp [eq]


/-- All patterns on the same r points of one cell are realized.
The complete pair-sum predicate read from the second column, and
any prescribed finite prefix of the basis, are independent of F. -/
theorem masks (g : Network) (N : ℕ) {b : ℕ} (hb : 0 < b) (bb : b < 17)
    (r M : ℕ) :
    ∃ (i : ℕ) (Q : (Fin r → Prop) → ℕ → Prop),
      N ≤ i ∧ r ≤ i+2 ∧
      StrictMono (fun j : Fin r => line (pp i j.val)) ∧
      (∀ j : Fin r, M < pp i j.val ∧ source N (pp i j.val) ∧ M < line (pp i j.val)) ∧
      Function.Injective (fun F => family N (Q F)) ∧
      ∀ F, Admissible g N b (Q F) ∧
        pairs (readQ (family N (Q F))) = pairs (core g N b) ∧
        (∀ m ≤ M, m ∈ family N (Q F) ↔ m ∈ family N (core g N b)) ∧
        (∀ j : Fin r, collision (family N (Q F)) 3 (line (pp i j.val)) ∧
          (line (pp i j.val) ∉ resSumset (family N (Q F)) 3 ↔ F j)) ∧
        (∀ m ≥ 3, m ∉ resSumset (family N (Q F)) 3 ↔
          ∃ j : Fin r, F j ∧ m = line (pp i j.val)) := by
  let i := N + M + r
  let x (j : Fin r) := pp i j.val
  let add (F : Fin r → Prop) (n : ℕ) := ∃ j, F j ∧ n = x j
  let Q (F : Fin r → Prop) := extend g N b (add F)
  have ni : N ≤ i := by unfold i; omega
  have mi : M ≤ i := by unfold i; omega
  have ri : r ≤ i+2 := by unfold i; omega
  have cap (j : Fin r) : j.val ≤ i+1 := by omega
  have mono : StrictMono x := fun _ _ h => pp_strict i h
  have large (j : Fin r) : M < x j := by
    have := pp_large i j.val
    unfold x
    omega
  have src (j : Fin r) : source N (x j) := ⟨i,j.val,ni,cap j,rfl⟩
  have sub (F : Fin r → Prop) : ∀ n, add F n → source N n := by
    rintro n ⟨j,_,rfl⟩
    exact src j
  have inCell (F : Fin r → Prop) (a k : ℕ) (hk : k ≤ a+1)
      (h : add F (pp a k)) : a = i := by
    obtain ⟨j,_,eq⟩ := h
    exact locate_cell hk (cap j) eq
  have adm (F : Fin r → Prop) : Admissible g N b (Q F) := by
    apply extension hb bb (sub F)
    intro a c k l _ _ hk hl h₁ h₂
    exact Or.inl ((inCell F a k hk h₁).trans (inCell F c l hl h₂).symm)
  have pattern (F : Fin r → Prop) (j : Fin r) :
      line (x j) ∉ resSumset (family N (Q F)) 3 ↔ F j := by
    refine (row_failure (g:=g) (D:=add F) hb bb (src j)).trans ?_
    constructor
    · rintro ⟨k,hk,eq⟩
      exact (mono.injective eq).symm ▸ hk
    · exact fun h => ⟨j,h,rfl⟩
  refine ⟨i,Q,ni,ri,?_,?_,?_,?_⟩
  · intro j k jk
    have := mono jk
    dsimp [line,x] at *
    omega
  · intro j
    refine ⟨large j,src j,?_⟩
    have := large j
    unfold x at this
    unfold line
    omega
  · intro F G same
    change family N (Q F) = family N (Q G) at same
    funext j
    apply propext
    rw [← pattern F j, ← pattern G j, same]
  · intro F
    refine ⟨adm F,?_,?_,fun j => ⟨repeated_line _ _ _,pattern F j⟩,?_⟩
    · have p0 : ¬source N 0 := fun h => (Nat.lt_irrefl 0) (source_pos h)
      have read : readQ (family N (Q F)) = Q F :=
        (readBack (E:=fun _ => False) (W:=fun _ => False) p0 (adm F).pos).2.1
      rw [read, (adm F).fixed]
    · intro m hm
      apply same_prefix (D:=add F) _ hm
      rintro n ⟨j,_,rfl⟩
      exact large j
    · intro m hm
      refine (failures (g:=g) hb bb (sub F) hm).trans ?_
      constructor
      · rintro ⟨n,⟨j,hj,rfl⟩,eq⟩
        exact ⟨j,hj,eq⟩
      · rintro ⟨j,hj,eq⟩
        exact ⟨x j,⟨j,hj,rfl⟩,eq⟩

end Erdos338.Four.Pair.Shift
