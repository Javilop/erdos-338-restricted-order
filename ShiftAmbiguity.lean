import ShiftHub
import ShiftMask

/-!
The second column may acquire arbitrary extra source points in two touching
cells. Nonzero residues are absorbed by the filler. An old point of residue
zero is in a universal cell, so its sums with new points are already present.
The complete pair support and any chosen initial segment of the basis can
therefore be kept fixed while prescribing a late pattern of missing rows.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift.Ambiguity

variable {g : Network} {N b n m i j k l : ℕ} {Z D : ℕ → Prop}

def add (g : Network) (N b : ℕ) (Z D : ℕ → Prop) (n : ℕ) : Prop :=
  hub g N b Z n ∨ D n

private theorem central (hb : 0 < b) (bb : b < 17)
    (h : hub g N b Z n) (zero : n%17 = 0) :
    ∃ i k, N ≤ i ∧ k ≤ i+1 ∧ Z i ∧ n = pp i k := by
  rcases h with hc | ⟨i,k,ni,hk,zi,e | e⟩
  · exact (core_away hb bb hc zero).elim
  · exact ⟨i,k,ni,hk,zi,e⟩
  · have := pp_mod i k
    have := offs_mod b 0
    omega

private theorem old_new (hb : 0 < b) (bb : b < 17)
    (h : hub g N b Z n) (p : source N m) : pairs (hub g N b Z) (n+m) := by
  obtain ⟨j,l,nj,hl,rfl⟩ := p
  by_cases zero : n%17 = 0
  · obtain ⟨i,k,ni,hk,zi,rfl⟩ := central hb bb h zero
    exact (hub_edge (hub_minimal g N Z hb bb) ni nj hk hl).mpr (Or.inl zi)
  · have := pp_large j l
    have := pp_mod j l
    obtain ⟨x,y,hx,hy,ne,eq⟩ :=
      fill_pair (n:=n + pp j l) hb bb (by omega) (by omega)
    exact ⟨x,y,Or.inl (Or.inl hx),Or.inl (Or.inl hy),ne,eq⟩

/-- The extra sources need only form a clique for the indicated cell relation.
This allows arbitrary extra entries in universal cells as well. -/
theorem extension (hb : 0 < b) (bb : b < 17) (sub : ∀ n, D n → source N n)
    (ok : ∀ i j k l, N ≤ i → N ≤ j → k ≤ i+1 → l ≤ j+1 →
      D (pp i k) → D (pp j l) → Z i ∨ Z j ∨ Touch g i j) :
    Layout g N b Z (add g N b Z D) := by
  have base := hub_minimal g N Z hb bb
  refine ⟨hb,bb,?_,fun _ h => Or.inl h,?_⟩
  · rintro (hc|hd)
    · exact base.pos hc
    · exact (Nat.lt_irrefl 0) (source_pos (sub _ hd))
  · funext s
    apply propext
    constructor
    · rintro ⟨x,y,hx,hy,ne,rfl⟩
      rcases hx with cx | dx <;> rcases hy with cy | dy
      · exact ⟨x,y,cx,cy,ne,rfl⟩
      · exact old_new hb bb cx (sub _ dy)
      · rw [Nat.add_comm]
        exact old_new hb bb cy (sub _ dx)
      · obtain ⟨i,k,ni,hk,rfl⟩ := sub _ dx
        obtain ⟨j,l,nj,hl,rfl⟩ := sub _ dy
        exact (hub_edge base ni nj hk hl).mpr (ok i j k l ni nj hk hl dx dy)
    · rintro ⟨x,y,hx,hy,ne,eq⟩
      exact ⟨x,y,Or.inl hx,Or.inl hy,ne,eq⟩

/-- Conversely even preservation of the pair support forces this relation. -/
theorem necessary (hb : 0 < b) (bb : b < 17)
    (fixed : pairs (add g N b Z D) = pairs (hub g N b Z))
    (ni : N ≤ i) (nj : N ≤ j) (hk : k ≤ i+1) (hl : l ≤ j+1)
    (di : D (pp i k)) (dj : D (pp j l)) : Z i ∨ Z j ∨ Touch g i j := by
  by_cases eq : pp i k = pp j l
  · exact Or.inr (Or.inr (Or.inl (locate_cell hk hl eq)))
  · apply (hub_edge (hub_minimal g N Z hb bb) ni nj hk hl).mp
    rw [← fixed]
    exact ⟨_,_,Or.inr di,Or.inr dj,eq,rfl⟩

/-- On source rows the only obstructions are a universal cell or an added point. -/
theorem row_failure (hb : 0 < b) (bb : b < 17) (ni : N ≤ i) (hk : k ≤ i+1) :
    line (pp i k) ∉ resSumset (family N (add g N b Z D)) 3 ↔ Z i ∨ D (pp i k) := by
  have src : source N (pp i k) := ⟨i,k,ni,hk,rfl⟩
  have pos := source_pos src
  constructor
  · intro fail
    by_contra off
    apply fail
    apply primary pos
    right
    rintro (hc|hd)
    · obtain ⟨j,l,_,hl,zj,eq⟩ := central hb bb hc (pp_mod i k)
      exact off (Or.inl ((locate_cell hk hl eq).symm ▸ zj))
    · exact off (Or.inr hd)
  · intro h
    apply obstruction pos
    refine ⟨src,?_,?_⟩
    · rcases h with zi|hd
      · exact Or.inl (Or.inr ⟨i,k,ni,hk,zi,Or.inl rfl⟩)
      · exact Or.inr hd
    · rintro ⟨_,_,_,falseTag,_⟩
      exact falseTag

/-- Arbitrary selections from two touching outside cells, possibly equal. -/
theorem two_cells {a c : ℕ} (hb : 0 < b) (bb : b < 17)
    (za : ¬ Z a) (zc : ¬ Z c) (hit : Touch g a c)
    (sub : ∀ n, D n → ∃ j k, N ≤ j ∧ k ≤ j+1 ∧ (j=a ∨ j=c) ∧ n = pp j k) :
    Layout g N b Z (add g N b Z D) ∧
    ∀ j k, N ≤ j → k ≤ j+1 → (j=a ∨ j=c) →
      (line (pp j k) ∉ resSumset (family N (add g N b Z D)) 3 ↔ D (pp j k)) := by
  have fromCell {d e : ℕ} (he : e ≤ d+1) (hd : D (pp d e)) : d=a ∨ d=c := by
    obtain ⟨j,k,_,hk,hj,eq⟩ := sub _ hd
    rwa [locate_cell he hk eq]
  constructor
  · apply extension hb bb
    · intro n hn
      obtain ⟨j,k,nj,hk,_,eq⟩ := sub _ hn
      exact ⟨j,k,nj,hk,eq⟩
    · intro i j k l _ _ hk hl di dj
      refine Or.inr (Or.inr ?_)
      rcases fromCell hk di with rfl|rfl <;> rcases fromCell hl dj with rfl|rfl
      · exact Or.inl rfl
      · exact hit
      · exact hit.symm
      · exact Or.inl rfl
  · intro j k nj hk hj
    have outside : ¬ Z j := by rcases hj with rfl|rfl <;> assumption
    rw [row_failure hb bb nj hk, or_iff_right outside]

/-- Initial membership information is unchanged if all additions are late. -/
theorem same_prefix {M : ℕ} (above : ∀ n, D n → M < n) (hm : m ≤ M) :
    m ∈ family N (add g N b Z D) ↔ m ∈ family N (hub g N b Z) := by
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
    simp only [column,add,off,or_false]
  · simp [eq]

/-- This records the full effect of adding source rows, including all
pre-existing failures at the universal cells. -/
theorem failures (hb : 0 < b) (bb : b < 17) (sub : ∀ n, D n → source N n)
    (hm : 3 ≤ m) :
    m ∉ resSumset (family N (add g N b Z D)) 3 ↔
      (∃ i k, N ≤ i ∧ k ≤ i+1 ∧ Z i ∧ m = line (pp i k)) ∨
      ∃ n, D n ∧ m = line n := by
  constructor
  · intro miss
    rcases rows (source N) (add g N b Z D) (fun _ => False) (fun _ => False) m hm
      with hit|⟨n,pos,rfl⟩
    · exact (miss hit).elim
    by_cases h : source N n
    · obtain ⟨i,k,ni,hk,rfl⟩ := h
      rcases (row_failure (g:=g) (Z:=Z) (D:=D) hb bb ni hk).mp miss with zi|hd
      · exact Or.inl ⟨i,k,ni,hk,zi,rfl⟩
      · exact Or.inr ⟨_,hd,rfl⟩
    · exact (miss (primary pos (Or.inl h))).elim
  · rintro (⟨i,k,ni,hk,zi,rfl⟩|⟨n,hd,rfl⟩)
    · exact (row_failure hb bb ni hk).mpr (Or.inl zi)
    · obtain ⟨i,k,ni,hk,rfl⟩ := sub n hd
      exact (row_failure hb bb ni hk).mpr (Or.inr hd)

/-- For any bounded choice of universal cells, all binary patterns
can occur at the same late points. The full second-column pair support
and every membership bit in the prescribed prefix are fixed. -/
theorem masks (g : Network) (N : ℕ) {b : ℕ} (hb : 0 < b) (bb : b < 17)
    (Z : ℕ → Prop) (bound : ∃ K, ∀ j, K ≤ j → ¬Z j) (r M : ℕ) :
    ∃ (i : ℕ) (Q : (Fin r → Prop) → ℕ → Prop),
      N ≤ i ∧ M ≤ i ∧ ¬Z i ∧ r ≤ i+2 ∧
      StrictMono (fun j : Fin r => line (pp i j.val)) ∧
      (∀ j : Fin r, M < pp i j.val ∧ source N (pp i j.val) ∧ M < line (pp i j.val)) ∧
      Function.Injective (fun F => family N (Q F)) ∧
      ∀ F, Layout g N b Z (Q F) ∧
        pairs (readQ (family N (Q F))) = pairs (hub g N b Z) ∧
        (∀ m ≤ M, m ∈ family N (Q F) ↔ m ∈ family N (hub g N b Z)) ∧
        (∀ j : Fin r, collision (family N (Q F)) 3 (line (pp i j.val)) ∧
          (line (pp i j.val) ∉ resSumset (family N (Q F)) 3 ↔ F j)) ∧
        (∀ m ≥ 3, m ∉ resSumset (family N (Q F)) 3 ↔
          (∃ a k, N ≤ a ∧ k ≤ a+1 ∧ Z a ∧ m = line (pp a k)) ∨
          ∃ j : Fin r, F j ∧ m = line (pp i j.val)) := by
  obtain ⟨K,bound⟩ := bound
  let i := K + N + M + r
  let x (j : Fin r) := pp i j.val
  let D (F : Fin r → Prop) (n : ℕ) := ∃ j, F j ∧ n = x j
  let Q (F : Fin r → Prop) := add g N b Z (D F)
  have ni : N ≤ i := by unfold i; omega
  have mi : M ≤ i := by unfold i; omega
  have ri : r ≤ i+2 := by unfold i; omega
  have zi : ¬ Z i := bound i (by unfold i; omega)
  have cap (j : Fin r) : j.val ≤ i+1 := by omega
  have mono : StrictMono x := fun _ _ h => pp_strict i h
  have large (j : Fin r) : M < x j := by
    have := pp_large i j.val
    unfold x
    omega
  have src (j : Fin r) : source N (x j) := ⟨i,j.val,ni,cap j,rfl⟩
  have sub (F : Fin r → Prop) : ∀ n, D F n → source N n := by
    rintro n ⟨j,_,rfl⟩
    exact src j
  have adm (F : Fin r → Prop) : Layout g N b Z (Q F) := by
    apply (two_cells (D:=D F) hb bb zi zi (show Touch g i i from Or.inl rfl) ?_).1
    rintro n ⟨j,_,rfl⟩
    exact ⟨i,j.val,ni,cap j,Or.inl rfl,rfl⟩
  have pattern (F : Fin r → Prop) (j : Fin r) :
      line (x j) ∉ resSumset (family N (Q F)) 3 ↔ F j := by
    change line (pp i j.val) ∉ resSumset (family N (add g N b Z (D F))) 3 ↔ F j
    rw [row_failure hb bb ni (cap j), or_iff_right zi]
    constructor
    · rintro ⟨k,hk,eq⟩
      exact (mono.injective eq).symm ▸ hk
    · exact fun h => ⟨j,h,rfl⟩
  refine ⟨i,Q,ni,mi,zi,ri,?_,?_,?_,?_⟩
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
      apply same_prefix (D:=D F) _ hm
      rintro n ⟨j,_,rfl⟩
      exact large j
    · intro m hm
      refine (failures (g:=g) (Z:=Z) hb bb (sub F) hm).trans (or_congr Iff.rfl ?_)
      constructor
      · rintro ⟨n,⟨j,hj,rfl⟩,eq⟩
        exact ⟨j,hj,eq⟩
      · rintro ⟨j,hj,eq⟩
        exact ⟨x j,⟨j,hj,rfl⟩,eq⟩

end Erdos338.Four.Pair.Shift.Ambiguity
