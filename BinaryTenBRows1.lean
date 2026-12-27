import BinaryTenBSym

namespace Erdos338.Binary.TenB
set_option autoImplicit false
variable {n m : ℤ}

/- The ten surviving directions and the simultaneous induction statement. -/
def v1 : V := ⟨1,1,1,1⟩
def v2 : V := ⟨4,-1,-1,-1⟩
def v3 : V := ⟨-3,2,2,0⟩
def v4 : V := ⟨1,1,1,0⟩
def v5 : V := ⟨1,1,0,0⟩
def v6 : V := ⟨1,-4,0,0⟩
def v7 : V := ⟨1,0,0,0⟩
def v8 : V := ⟨0,1,1,1⟩
def v9 : V := ⟨0,3,3,1⟩
def v10 : V := ⟨0,1,1,-3⟩

structure Stage (n m : ℤ) : Prop where
  r1 : Fixed n m v1
  r2 : Fixed n m v2
  r3 : Fixed n m v3
  r4 : Fixed n m v4
  r5 : Fixed n m v5
  r6 : Fixed n m v6
  r7 : Fixed n m v7
  r8 : Fixed n m v8
  r9 : Fixed n m v9
  r10 : Fixed n m v10

-- A 1111. The three directions span the annihilator of the row mod 3.
private theorem span1 (E : V)
    (a : 3 ∣ dot E ⟨1,0,1,1⟩) (b : 3 ∣ dot E ⟨1,1,0,1⟩) (c : 3 ∣ dot E ⟨1,1,1,0⟩) :
    Near 3 E v1 := by
  simp only [dot] at a b c
  apply Near.of_dvd (E.a) <;> simp only [v1] <;> omega

theorem next1 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v1 := by
  have strike : Strike v1 ⟨0,-1,1,1⟩ := by decide +kernel
  have l0 : Lift n m v1 ⟨1,0,1,1⟩ :=
    lift_of bad hm _ strike old.r1.na.nc.nd
      ⟨-1,-1,-1,0⟩ ⟨-1,0,-1,1⟩ ⟨0,1,0,1⟩ 1 (by decide +kernel)
  have l1 : Lift n m v1 ⟨1,1,0,1⟩ :=
    lift_of bad hm _ strike old.r1.na.nb.nd
      ⟨-1,-1,-1,0⟩ ⟨-1,-1,0,1⟩ ⟨0,0,1,1⟩ 1 (by decide +kernel)
  have l2 : Lift n m v1 ⟨1,1,1,0⟩ :=
    lift_of bad hm _ strike old.r1.na.nb.nc
      ⟨-1,-1,0,-1⟩ ⟨-1,-1,1,0⟩ ⟨0,0,1,1⟩ 1 (by decide +kernel)
  exact lift_three l0 l1 l2 old.r1 span1

-- A 1222. The three directions span the annihilator of the row mod 3.
private theorem span2 (E : V)
    (a : 3 ∣ dot E ⟨1,-1,-1,0⟩) (b : 3 ∣ dot E ⟨1,-1,0,-1⟩) (c : 3 ∣ dot E ⟨1,0,-1,-1⟩) :
    Near 3 E v2 := by
  simp only [dot] at a b c
  apply Near.of_dvd (E.a) <;> simp only [v2] <;> omega

theorem next2 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v2 := by
  have strike : Strike v2 ⟨0,-1,1,1⟩ := by decide +kernel
  have l0 : Lift n m v2 ⟨1,-1,-1,0⟩ :=
    lift_of bad hm _ strike old.r9.nd
      ⟨-1,0,1,-1⟩ ⟨1,-1,0,-1⟩ ⟨1,0,0,0⟩ 2 (by decide +kernel)
  have l1 : Lift n m v2 ⟨1,-1,0,-1⟩ :=
    lift_of bad hm _ strike old.r9.nd.cd
      ⟨-1,0,-1,1⟩ ⟨1,-1,-1,0⟩ ⟨1,0,0,0⟩ 2 (by decide +kernel)
  have l2 : Lift n m v2 ⟨1,0,-1,-1⟩ :=
    lift_of bad hm _ strike old.r9.nd.bd
      ⟨-1,-1,0,1⟩ ⟨1,-1,-1,0⟩ ⟨1,0,0,0⟩ 2 (by decide +kernel)
  exact lift_three l0 l1 l2 old.r2 span2

-- B 0110. The three directions span the annihilator of the row mod 3.
private theorem span3 (E : V)
    (a : 3 ∣ dot E ⟨0,1,-1,-1⟩) (b : 3 ∣ dot E ⟨0,1,-1,1⟩) (c : 3 ∣ dot E ⟨1,-1,1,0⟩) :
    Near 3 E v3 := by
  simp only [dot] at a b c
  apply Near.of_dvd (-E.b) <;> simp only [v3] <;> omega

theorem next3 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v3 := by
  have strike : Strike v3 ⟨0,1,1,1⟩ := by decide +kernel
  have l0 : Lift n m v3 ⟨0,1,-1,-1⟩ :=
    lift_of bad hm _ strike old.r3
      ⟨-1,-1,0,1⟩ ⟨-1,0,-1,-1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  have l1 : Lift n m v3 ⟨0,1,-1,1⟩ :=
    lift_of bad hm _ strike old.r3
      ⟨-1,-1,0,-1⟩ ⟨-1,0,-1,1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  have l2 : Lift n m v3 ⟨1,-1,1,0⟩ :=
    lift_of bad hm _ strike old.r6.na.nb.bc
      ⟨-1,1,0,-1⟩ ⟨0,-1,1,-1⟩ ⟨0,1,0,0⟩ (-1) (by decide +kernel)
  exact lift_three l0 l1 l2 old.r3 span3

-- B 1110. The three directions span the annihilator of the row mod 3.
private theorem span4 (E : V)
    (a : 3 ∣ dot E ⟨0,1,-1,-1⟩) (b : 3 ∣ dot E ⟨0,1,-1,1⟩) (c : 3 ∣ dot E ⟨1,-1,0,-1⟩) :
    Near 3 E v4 := by
  simp only [dot] at a b c
  apply Near.of_dvd (E.a) <;> simp only [v4] <;> omega

theorem next4 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v4 := by
  have strike : Strike v4 ⟨0,1,1,1⟩ := by decide +kernel
  have l0 : Lift n m v4 ⟨0,1,-1,-1⟩ :=
    lift_of bad hm _ strike old.r4
      ⟨-1,-1,0,1⟩ ⟨-1,0,-1,-1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  have l1 : Lift n m v4 ⟨0,1,-1,1⟩ :=
    lift_of bad hm _ strike old.r4
      ⟨-1,-1,0,-1⟩ ⟨-1,0,-1,1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  have l2 : Lift n m v4 ⟨1,-1,0,-1⟩ :=
    lift_of bad hm _ strike old.r4
      ⟨-1,-1,0,-1⟩ ⟨-1,-1,0,1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  exact lift_three l0 l1 l2 old.r4 span4

-- C 1100. The three directions span the annihilator of the row mod 3.
private theorem span5 (E : V)
    (a : 3 ∣ dot E ⟨1,-1,-1,0⟩) (b : 3 ∣ dot E ⟨1,-1,0,-1⟩) (c : 3 ∣ dot E ⟨1,-1,0,1⟩) :
    Near 3 E v5 := by
  simp only [dot] at a b c
  apply Near.of_dvd (E.a) <;> simp only [v5] <;> omega

theorem next5 (bad : Bad n) (hm : m≠0) (old : Stage n m) : Fixed n (3*m) v5 := by
  have strike : Strike v5 ⟨0,1,1,1⟩ := by decide +kernel
  have l0 : Lift n m v5 ⟨1,-1,-1,0⟩ :=
    lift_of bad hm _ strike old.r5
      ⟨0,1,1,-1⟩ ⟨1,0,-1,-1⟩ ⟨0,0,1,0⟩ 0 (by decide +kernel)
  have l1 : Lift n m v5 ⟨1,-1,0,-1⟩ :=
    lift_of bad hm _ strike old.r5
      ⟨0,1,-1,1⟩ ⟨1,0,-1,-1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  have l2 : Lift n m v5 ⟨1,-1,0,1⟩ :=
    lift_of bad hm _ strike old.r5
      ⟨0,1,-1,-1⟩ ⟨1,0,-1,1⟩ ⟨0,0,0,1⟩ 0 (by decide +kernel)
  exact lift_three l0 l1 l2 old.r5 span5

end Erdos338.Binary.TenB
