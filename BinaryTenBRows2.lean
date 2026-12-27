import BinaryTenBRows1

namespace Erdos338.Binary.TenB
set_option autoImplicit false
variable {n m : ℤ}

-- C 1200. The three directions span the annihilator of the row mod 3.
private theorem span6 (E : V)
    (a : 3 ∣ dot E ⟨1,1,-1,0⟩) (b : 3 ∣ dot E ⟨1,1,0,-1⟩) (c : 3 ∣ dot E ⟨1,1,0,1⟩) :
    Near 3 E v6 := by
  simp only [dot] at a b c
  apply Near.of_dvd (E.a) <;> simp only [v6] <;> omega

theorem next6 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v6 := by
  have strike : Strike v6 ⟨0,1,1,1⟩ := by decide +kernel
  have l0 : Lift n m v6 ⟨1,1,-1,0⟩ :=
    lift_of bad hm _ strike old.r3.na.nb.nc
      ⟨1,-1,-1,0⟩ ⟨1,1,0,-1⟩ ⟨0,-1,1,0⟩ (-1) (by decide +kernel)
  have l1 : Lift n m v6 ⟨1,1,0,-1⟩ :=
    lift_of bad hm _ strike old.r3.na.nb.nc.cd
      ⟨1,-1,0,-1⟩ ⟨1,1,-1,0⟩ ⟨0,-1,0,1⟩ (-1) (by decide +kernel)
  have l2 : Lift n m v6 ⟨1,1,0,1⟩ :=
    lift_of bad hm _ strike old.r3.na.nb.cd
      ⟨1,-1,0,1⟩ ⟨1,1,-1,0⟩ ⟨0,1,0,1⟩ (-1) (by decide +kernel)
  exact lift_three l0 l1 l2 old.r6 span6

-- D 1000. The three directions span the annihilator of the row mod 3.
private theorem span7 (E : V)
    (a : 3 ∣ dot E ⟨0,1,-1,-1⟩) (b : 3 ∣ dot E ⟨0,1,-1,1⟩) (c : 3 ∣ dot E ⟨0,1,1,-1⟩) :
    Near 3 E v7 := by
  simp only [dot] at a b c
  apply Near.of_dvd (E.a) <;> simp only [v7] <;> omega

theorem next7 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v7 := by
  have strike : Strike v7 ⟨1,0,1,1⟩ := by decide +kernel
  have l0 : Lift n m v7 ⟨0,1,-1,-1⟩ :=
    lift_of bad hm _ strike old.r7
      ⟨1,-1,0,1⟩ ⟨1,0,-1,-1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  have l1 : Lift n m v7 ⟨0,1,-1,1⟩ :=
    lift_of bad hm _ strike old.r7
      ⟨1,-1,0,-1⟩ ⟨1,0,-1,1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  have l2 : Lift n m v7 ⟨0,1,1,-1⟩ :=
    lift_of bad hm _ strike old.r7
      ⟨1,-1,-1,0⟩ ⟨1,0,1,-1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  exact lift_three l0 l1 l2 old.r7 span7

-- E 0111. The three directions span the annihilator of the row mod 3.
private theorem span8 (E : V)
    (a : 3 ∣ dot E ⟨1,-1,0,1⟩) (b : 3 ∣ dot E ⟨1,-1,1,0⟩) (c : 3 ∣ dot E ⟨1,0,-1,1⟩) :
    Near 3 E v8 := by
  simp only [dot] at a b c
  apply Near.of_dvd (E.b) <;> simp only [v8] <;> omega

theorem next8 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v8 := by
  have strike : Strike v8 ⟨1,0,1,1⟩ := by decide +kernel
  have l0 : Lift n m v8 ⟨1,-1,0,1⟩ :=
    lift_of bad hm _ strike old.r8
      ⟨-1,0,-1,-1⟩ ⟨-1,-1,0,-1⟩ ⟨1,0,0,0⟩ 0 (by decide +kernel)
  have l1 : Lift n m v8 ⟨1,-1,1,0⟩ :=
    lift_of bad hm _ strike old.r8
      ⟨-1,0,-1,-1⟩ ⟨-1,-1,-1,0⟩ ⟨1,0,0,0⟩ 0 (by decide +kernel)
  have l2 : Lift n m v8 ⟨1,0,-1,1⟩ :=
    lift_of bad hm _ strike old.r8
      ⟨-1,-1,0,-1⟩ ⟨-1,0,-1,-1⟩ ⟨1,0,0,0⟩ 0 (by decide +kernel)
  exact lift_three l0 l1 l2 old.r8 span8

-- F 0001. The three directions span the annihilator of the row mod 3.
private theorem span9 (E : V)
    (a : 3 ∣ dot E ⟨1,-1,-1,0⟩) (b : 3 ∣ dot E ⟨1,-1,1,0⟩) (c : 3 ∣ dot E ⟨1,1,-1,0⟩) :
    Near 3 E v9 := by
  simp only [dot] at a b c
  apply Near.of_dvd (E.d) <;> simp only [v9] <;> omega

theorem next9 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v9 := by
  have strike : Strike v9 ⟨0,1,1,1⟩ := by decide +kernel
  have l0 : Lift n m v9 ⟨1,-1,-1,0⟩ :=
    lift_of bad hm _ strike old.r2.nd
      ⟨1,-1,1,0⟩ ⟨0,-1,-1,-1⟩ ⟨0,0,1,1⟩ (-2) (by decide +kernel)
  have l1 : Lift n m v9 ⟨1,-1,1,0⟩ :=
    lift_of bad hm _ strike old.r9
      ⟨-1,0,-1,1⟩ ⟨1,-1,0,1⟩ ⟨1,0,0,0⟩ 0 (by decide +kernel)
  have l2 : Lift n m v9 ⟨1,1,-1,0⟩ :=
    lift_of bad hm _ strike old.r9
      ⟨-1,-1,0,1⟩ ⟨1,0,-1,1⟩ ⟨1,0,0,0⟩ 0 (by decide +kernel)
  exact lift_three l0 l1 l2 old.r9 span9

-- F 0110. The three directions span the annihilator of the row mod 3.
private theorem span10 (E : V)
    (a : 3 ∣ dot E ⟨0,1,-1,-1⟩) (b : 3 ∣ dot E ⟨0,1,-1,1⟩) (c : 3 ∣ dot E ⟨1,-1,1,0⟩) :
    Near 3 E v10 := by
  simp only [dot] at a b c
  apply Near.of_dvd (E.b) <;> simp only [v10] <;> omega

theorem next10 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v10 := by
  have strike : Strike v10 ⟨0,1,1,1⟩ := by decide +kernel
  have l0 : Lift n m v10 ⟨0,1,-1,-1⟩ :=
    lift_of bad hm _ strike old.r10.nb.nc.nd.cd
      ⟨-1,-1,1,0⟩ ⟨-1,0,-1,-1⟩ ⟨0,-1,0,1⟩ 1 (by decide +kernel)
  have l1 : Lift n m v10 ⟨0,1,-1,1⟩ :=
    lift_of bad hm _ strike old.r10.nb.nc.nd.bd
      ⟨-1,-1,0,-1⟩ ⟨-1,1,-1,0⟩ ⟨0,0,-1,1⟩ (-1) (by decide +kernel)
  have l2 : Lift n m v10 ⟨1,-1,1,0⟩ :=
    lift_of bad hm _ strike old.r10
      ⟨-1,1,0,-1⟩ ⟨1,0,1,-1⟩ ⟨1,0,0,0⟩ 0 (by decide +kernel)
  exact lift_three l0 l1 l2 old.r10 span10

theorem stages (bad : Bad n) (k : ℕ) : Stage n (3^(k+1)) := by
  induction k with
  | zero =>
    rw [pow_one]
    constructor <;> intro _ _ _ a <;> exact a
  | succ k ih =>
    rw [pow_succ']
    have hm : (3:ℤ)^(k+1)≠0 := pow_ne_zero _ (by decide)
    exact ⟨next1 bad hm ih,next2 bad hm ih,next3 bad hm ih,next4 bad hm ih,next5 bad hm ih,
      next6 bad hm ih,next7 bad hm ih,next8 bad hm ih,next9 bad hm ih,next10 bad hm ih⟩

end Erdos338.Binary.TenB
