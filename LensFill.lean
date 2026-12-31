import LensFillData

/-! The two shifted copies use residues 1 and -1. Only the optional
centres have residue zero. Their insertion preserves the pair support. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens.Mask

variable {B S : ℕ → Prop}

private theorem shifted (b : neat B) {n : ℕ} (a : around B n) :
    n % 32 = 31 ∨ n % 32 = 1 := by
  rcases a with h | ⟨i,h,rfl⟩
  · have := (b _ h).2
    omega
  · have := (b _ h).2
    omega

private theorem centre (b : neat B) (s : neat S) (n : ℕ) :
    col B S n ∧ n % 32 = 0 ↔ S n := by
  constructor
  · rintro ⟨f | a | h, zero⟩
    · simp [filler, zero] at f
    · have := shifted b a
      omega
    · exact h
  · exact fun h => ⟨Or.inr (Or.inr h), (s n h).2⟩

theorem read_col (b : neat B) (s : neat S) {n : ℕ} (a : n%32 = 0) :
    col B S n ↔ S n := by
  simpa [a] using centre b s n

theorem nonzero (b : neat B) (s : neat S) : ¬col B S 0 := by
  intro h
  have := (s 0 ((read_col b s rfl).mp h)).1
  omega

private theorem avoids (b : neat B) (s : neat S) {i j : ℕ}
    (f : filler i) (h : col B S j) : (i+j)%32 ≠ 0 := by
  simp [filler] at f
  rcases h with g | a | c
  · simp [filler] at g
    omega
  · have := shifted b a
    omega
  · have := (s _ c).2
    omega

theorem split_col (b : neat B) (s : neat S) {i j : ℕ}
    (hi : col B S i) (hj : col B S j) (a : (i+j)%32 = 0) :
    (S i ∧ S j) ∨ (around B i ∧ around B j) := by
  by_cases zero : i % 32 = 0
  · exact Or.inl ⟨(read_col b s zero).mp hi, (read_col b s (by omega)).mp hj⟩
  right
  constructor
  · rcases hi with f | h | c
    · exact (avoids b s f hj a).elim
    · exact h
    · exact (zero (s _ c).2).elim
  · rcases hj with f | h | c
    · exact (avoids b s f hi (by rwa [Nat.add_comm])).elim
    · exact h
    · have := (s _ c).2
      omega

private theorem cover : ∀ r : Fin 32, r.val ≠ 0 →
    ∃ j : Fin 32, filler j.val ∧ filler (r.val+32-j.val) := by
  unfold filler
  decide +kernel

private theorem lift_residue {n : ℕ} (big : 64 ≤ n) (nz : n%32 ≠ 0) :
    upperSum (col B (fun _ => False)) n := by
  obtain ⟨j,f,g⟩ := cover ⟨n%32, by omega⟩ nz
  have lt := j.isLt
  refine ⟨j.val,n-j.val,Or.inl f,Or.inl ?_,by omega,by omega⟩
  change filler (n%32+32-j.val) at g
  unfold filler at g ⊢
  rwa [show (n-j.val)%32 = (n%32+32-j.val)%32 by omega]

private theorem shifted_pair (b : neat B) {i j : ℕ} (hi : B i) (hj : B j) (le : i ≤ j) :
    upperSum (col B (fun _ => False)) (i+j) := by
  have := (b i hi).1
  have left : around B (i-1) := Or.inl (by rwa [show i-1+1 = i by omega])
  have right : around B (j+1) := Or.inr ⟨j,hj,rfl⟩
  exact ⟨i-1,j+1,Or.inr (Or.inl left),Or.inr (Or.inl right),by omega,by omega⟩

private theorem absorb (b : neat B) (s : neat S) (sub : ∀ i, S i → B i)
    {i j : ℕ} (hi : S i) (hj : col B S j) :
    upperSum (col B (fun _ => False)) (i+j) := by
  obtain ⟨big,zero⟩ := s i hi
  by_cases a : j%32 = 0
  · have bi := sub i hi
    have bj := sub j ((read_col b s a).mp hj)
    rcases Nat.le_total i j with le | le
    · exact shifted_pair b bi bj le
    · rw [Nat.add_comm]
      exact shifted_pair b bj bi le
  · exact lift_residue (by omega) (by omega)

/-- Every new sum is supplied by two distinct old entries, using
opposite shifts for multiples of 32 and the filler otherwise. -/
theorem fixed (b : neat B) (s : neat S) (sub : ∀ i, S i → B i) :
    upperSum (col B S) = upperSum (col B (fun _ => False)) := by
  funext n
  apply propext
  constructor
  · rintro ⟨i,j,hi,hj,ne,rfl⟩
    by_cases si : S i
    · exact absorb b s sub si hj
    by_cases sj : S j
    · rw [Nat.add_comm]
      exact absorb b s sub sj hi
    exact ⟨i,j,by simpa [col, si] using hi,by simpa [col, sj] using hj,ne,rfl⟩
  · have incl (i : ℕ) (hi : col B (fun _ => False) i) : col B S i :=
      hi.imp_right (Or.imp_right False.elim)
    rintro ⟨i,j,hi,hj,ne,rfl⟩
    exact ⟨i,j,incl i hi,incl j hj,ne,rfl⟩

end Erdos338.Four.Lens.Mask
