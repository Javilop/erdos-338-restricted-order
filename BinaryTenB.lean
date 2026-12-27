import BinaryTenBCases

/-!
The double of [2,0,5]. The theorem takes a primitive sum of four squares,
with a distinguished final coordinate. Move that coordinate to the front
for the residue calculations. Its parity is immaterial once the other
three have equal parity.
-/
namespace Erdos338.Binary
set_option autoImplicit false
namespace TenB
variable {n : ℤ} {x : V}

private theorem alternatives {a b : ℤ} (ha : a%5 ≠ 0) (hb : b%5 ≠ 0) :
    b%5=a%5 ∨ (-b)%5=a%5 ∨ b%5=(2*(a%5))%5 ∨ (-b)%5=(2*(a%5))%5 := by
  rcases (show a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega) with h|h|h|h <;>
    rw [h] <;> norm_num <;> omega

private theorem match_nonzero {a b : ℤ} (ha : a%5 ≠ 0) (miss : ¬5 ∣ a^2+b^2) :
    (b%5=0 ∨ b%5=a%5) ∨ (-b)%5=a%5 := by
  by_cases hb : b%5=0
  · exact Or.inl (Or.inl hb)
  rcases alternatives ha hb with h|h|h|h
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
  · apply False.elim
    apply miss
    have e : 5 ∣ b-2*a := by omega
    rw [show a^2+b^2 = (b-2*a)*(b+2*a)+5*a^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left e _) (dvd_mul_right _ _)
  · apply False.elim
    apply miss
    have e : 5 ∣ b+2*a := by omega
    rw [show a^2+b^2 = (b-2*a)*(b+2*a)+5*a^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right e _) (dvd_mul_right _ _)

private theorem ready (miss : Miss n x)
    (b : x.b%5=0 ∨ x.b%5=x.a%5)
    (c : x.c%5=0 ∨ x.c%5=x.a%5)
    (d : x.d%5=0 ∨ x.d%5=x.a%5) : False := by
  rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d
  · apply caseD miss
    apply Near.of_dvd x.a <;> simp only [v7] <;> omega
  · apply caseC miss.bd
    apply Near.of_dvd x.a <;> simp only [v5,bd] <;> omega
  · apply caseC miss.bc
    apply Near.of_dvd x.a <;> simp only [v5,bc] <;> omega
  · apply caseB miss.bd
    apply Near.of_dvd x.a <;> simp only [v4,bd] <;> omega
  · apply caseC miss
    apply Near.of_dvd x.a <;> simp only [v5] <;> omega
  · apply caseB miss.cd
    apply Near.of_dvd x.a <;> simp only [v4,cd] <;> omega
  · apply caseB miss
    apply Near.of_dvd x.a <;> simp only [v4] <;> omega
  · apply caseA miss
    apply Near.of_dvd x.a <;> simp only [v1] <;> omega

private theorem ready_cd (miss : Miss n x) (a : x.a%5 ≠ 0)
    (b : x.b%5=0 ∨ x.b%5=x.a%5) (c : x.c%5=0 ∨ x.c%5=x.a%5) : False := by
  have hd : ¬5 ∣ x.a^2+x.d^2 := fun h => miss.1 miss.2.1 (Or.inr (Or.inr h))
  rcases match_nonzero a hd with d|d
  · exact ready miss b c d
  · exact ready miss.nd b c (Or.inr d)

private theorem ready_b (miss : Miss n x) (a : x.a%5 ≠ 0)
    (b : x.b%5=0 ∨ x.b%5=x.a%5) : False := by
  have hc : ¬5 ∣ x.a^2+x.c^2 := fun h => miss.1 miss.2.1 (Or.inr (Or.inl h))
  rcases match_nonzero a hc with c|c
  · exact ready_cd miss a b c
  · exact ready_cd miss.nc a b (Or.inr c)

/-- If the distinguished coordinate is a multiple of five, none of
the remaining coordinates is a multiple of five. -/
private theorem not_zero (miss : Miss n x) (a : x.a%5=0) : x.b%5 ≠ 0 := by
  intro b
  apply miss.1 miss.2.1
  left
  rw [pow_two,pow_two]
  exact dvd_add (dvd_mul_of_dvd_left (show 5 ∣ x.a by omega) _)
    (dvd_mul_of_dvd_left (show 5 ∣ x.b by omega) _)

private theorem zero_a (miss : Miss n x) (a : x.a%5=0) (e : x.c%5=x.b%5) : False := by
  have hd : x.d%5≠0 := not_zero miss.bd a
  rcases alternatives (not_zero miss a) hd with h|h|h|h
  · apply caseE miss
    apply Near.of_dvd x.b <;> simp only [v8] <;> omega
  · apply caseE miss.nd
    apply Near.of_dvd x.b <;> simp only [v8,nd] <;> omega
  · apply caseF miss
    apply Near.of_dvd x.b <;> simp only [v10] <;> omega
  · apply caseF miss.nd
    apply Near.of_dvd x.b <;> simp only [v10,nd] <;> omega

theorem impossible (miss : Miss n x) : False := by
  by_cases a : x.a%5=0
  · have hb := not_zero miss a
    have hc : x.c%5≠0 := not_zero miss.bc a
    have hd : x.d%5≠0 := not_zero miss.bd a
    rcases alternatives hb hc with e|e|e
    · exact zero_a miss a e
    · exact zero_a miss.nc a e
    rcases alternatives hb hd with f|f|f
    · exact zero_a miss.cd a f
    · exact zero_a miss.cd.nc a f
    have eq : x.d%5=x.c%5 ∨ (-x.d)%5=x.c%5 := by omega
    rcases eq with g|g
    · exact zero_a miss.bc.cd a g
    · exact zero_a miss.bc.cd.nc a g
  · have hb : ¬5 ∣ x.a^2+x.b^2 := fun h => miss.1 miss.2.1 (Or.inl h)
    rcases match_nonzero a hb with b|b
    · exact ready_b miss a b
    · exact ready_b miss.nb a (Or.inr b)

end TenB

theorem ten_B19 {n a b c d : ℤ} (large : 19 < n) (eq : a^2+b^2+c^2+d^2=n)
    (par : a%2=b%2 ∧ b%2=c%2)
    (prim : ∀ t : ℤ, t ∣ a → t ∣ b → t ∣ c → t ∣ d → t ∣ 1) :
    RepresentsTwo 2 0 5 n := by
  by_contra no
  apply TenB.impossible (n:=n) (x:=⟨d,a,b,c⟩)
  refine ⟨TenB.bad_of_failure no,⟨?_,par⟩,fun t hd ha hb hc => prim t ha hb hc hd,large⟩
  rw [← eq]
  simp only [TenB.dot]
  ring

theorem ten_B {n a b c d : ℤ} (large : 43 < n) (eq : a^2+b^2+c^2+d^2=n)
    (par : a%2=b%2 ∧ b%2=c%2 ∧ c%2≠d%2)
    (prim : ∀ t : ℤ, t ∣ a → t ∣ b → t ∣ c → t ∣ d → t ∣ 1) :
    RepresentsTwo 2 0 5 n :=
  ten_B19 (by omega) eq ⟨par.1,par.2.1⟩ prim

end Erdos338.Binary
