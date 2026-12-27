import ThreeSquaresLib.Main

/-!
Residue choices for the ternary construction. The only representation
theorem used is Juan Pablo Traverso Gianini's formalization of Gauss–Legendre.
-/

namespace Erdos338.Binary
set_option autoImplicit false

private def smallGood (n : ℤ) : Prop := n % 4 = 1 ∨ n % 4 = 2

private def good (n : ℤ) : Prop :=
  smallGood n ∨ n % 8 = 3 ∨ n % 16 = 4 ∨ n % 16 = 8

private theorem three_of_good (n : ℤ) (h : good n) (pos : 0 ≤ n) :
    ∃ x y z : ℤ, x^2+y^2+z^2 = n := by
  have rep : ∃ x y z : ℕ, x^2+y^2+z^2 = n.toNat := by
    apply (ThreeSquares.sum_three_sq_iff n.toNat).mpr
    rintro ⟨a,b,e⟩
    unfold good smallGood at h
    match a with
    | 0 => simp only [pow_zero, one_mul] at e; omega
    | 1 => simp only [pow_one] at e; omega
    | a+2 =>
      have dvd : 16 ∣ n.toNat := by
        exact ⟨4^a*(8*b+7),by rw [e,pow_add]; ring⟩
      omega
  obtain ⟨x,y,z,eq⟩ := rep
  refine ⟨x,y,z,?_⟩
  rw [← Int.toNat_of_nonneg pos]
  exact_mod_cast eq

/-- For d not divisible by 4, two of the four residues are already safe. -/
private theorem select4 (N d : ℤ) (hd : ¬4 ∣ d) :
    ∃ T : ℤ, 1 ≤ T ∧ T ≤ 3 ∧ smallGood (N - d*T) := by
  have ht : smallGood (N-d*1) ∨ smallGood (N-d*2) ∨ smallGood (N-d*3) := by
    unfold smallGood
    omega
  rcases ht with h|h|h
  · exact ⟨1,by decide,by decide,h⟩
  · exact ⟨2,by decide,by decide,h⟩
  · exact ⟨3,by decide,by decide,h⟩

/-- For d exactly divisible by 4, u modulo 4 controls N-du modulo 16. -/
private theorem select16 (N d : ℤ) (hd : d%8 = 4) :
    ∃ T : ℤ, 1 ≤ T ∧ T ≤ 3 ∧ good (N - d*T) := by
  have ht : good (N-d*1) ∨ good (N-d*2) ∨ good (N-d*3) := by
    unfold good smallGood
    omega
  rcases ht with h|h|h
  · exact ⟨1,by decide,by decide,h⟩
  · exact ⟨2,by decide,by decide,h⟩
  · exact ⟨3,by decide,by decide,h⟩

/-- In fact the first three choices suffice. -/
theorem three_select_short (N d : ℤ) (hd : ¬8 ∣ d) :
    ∃ T : ℤ, 1 ≤ T ∧ T ≤ 3 ∧ ∀ u : ℤ, u ≡ T [ZMOD 4] → 0 ≤ N - d*u →
      ∃ x y z : ℤ, x^2+y^2+z^2 = N - d*u := by
  by_cases h : 4 ∣ d
  · obtain ⟨T,lo,hi,hT⟩ := select16 N d (by omega)
    refine ⟨T,lo,hi,?_⟩
    intro u hu pos
    apply three_of_good _ _ pos
    obtain ⟨k,rfl⟩ := h
    have e : (k*u)%4 = (k*T)%4 := hu.mul_left k
    unfold good smallGood at hT ⊢
    rw [mul_assoc] at hT ⊢
    omega
  · obtain ⟨T,lo,hi,hT⟩ := select4 N d h
    refine ⟨T,lo,hi,?_⟩
    intro u hu pos
    apply three_of_good _ _ pos
    left
    have e : (d*u)%4 = (d*T)%4 := hu.mul_left d
    unfold smallGood at hT ⊢
    omega

theorem three_select (N d : ℤ) (hd : ¬8 ∣ d) :
    ∃ T : ℤ, 1 ≤ T ∧ T ≤ 4 ∧ ∀ u : ℤ, u ≡ T [ZMOD 4] → 0 ≤ N - d*u →
      ∃ x y z : ℤ, x^2+y^2+z^2 = N - d*u := by
  obtain ⟨T,lo,hi,h⟩ := three_select_short N d hd
  exact ⟨T,lo,by omega,h⟩

private theorem parity_sq (x : ℤ) : x^2%4 = x%2 := by
  rw [sq,Int.mul_emod]
  have h : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> omega

theorem three_odd (N : ℤ) (h : N % 4 = 1) (pos : 0 ≤ N) :
    ∃ x y z : ℤ, x^2+y^2+z^2=N ∧ x%2=1 ∧ y%2=0 ∧ z%2=0 := by
  obtain ⟨x,y,z,e⟩ := three_of_good N (Or.inl (Or.inl h)) pos
  have hx := parity_sq x
  have hy := parity_sq y
  have hz := parity_sq z
  by_cases oddx : x%2 = 1
  · exact ⟨x,y,z,e,oddx,by omega,by omega⟩
  by_cases oddy : y%2 = 1
  · exact ⟨y,x,z,by omega,oddy,by omega,by omega⟩
  exact ⟨z,x,y,by omega,by omega,by omega,by omega⟩

end Erdos338.Binary
