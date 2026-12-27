import BinaryTenBLocal
import BinaryTenBBound

/-! Six mod-five patterns. The displayed signed triples need not list
every successful reflection. This subset already forces the required
residues modulo three. -/
namespace Erdos338.Binary.TenB
set_option autoImplicit false
variable {n : ℤ} {x : V}

theorem caseA (miss : Miss n x) (h : Near 5 x v1) : False := by
  have J := local_test miss h
    [⟨0,1,-1,-1⟩,⟨0,1,-1,1⟩,⟨0,1,1,-1⟩,
     ⟨1,-1,0,1⟩,⟨1,0,1,-1⟩,⟨1,1,-1,0⟩]
    [v1,v2] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at J
  rcases J with ⟨w,rfl|rfl,hw⟩
  · exact exclude miss h hw (fun k => (stages miss.1 k).r1) ⟨0,0,0,1⟩ (by decide) (by decide)
  · have hh : Near 5 x v2 := by
      obtain ⟨l,E,rfl⟩ := h
      apply Near.of_dvd ((-1)*l) <;> simp only [mix,v1,v2] <;> omega
    exact exclude miss hh hw (fun k => (stages miss.1 k).r2) ⟨0,-1,0,0⟩ (by decide) (by decide)

theorem caseB (miss : Miss n x) (h : Near 5 x v4) : False := by
  have J := local_test miss h
    [⟨0,1,1,-1⟩,⟨1,-1,-1,0⟩,⟨1,0,1,-1⟩,
     ⟨1,0,1,1⟩,⟨1,1,0,-1⟩,⟨1,1,0,1⟩]
    [v3,v4] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at J
  rcases J with ⟨w,rfl|rfl,hw⟩
  · have hh : Near 5 x v3 := by
      obtain ⟨l,E,rfl⟩ := h
      apply Near.of_dvd ((-2)*l) <;> simp only [mix,v4,v3] <;> omega
    exact exclude miss hh hw (fun k => (stages miss.1 k).r3) ⟨-1,-1,0,0⟩ (by decide) (by decide)
  · exact exclude miss h hw (fun k => (stages miss.1 k).r4) ⟨0,0,1,0⟩ (by decide) (by decide)

theorem caseC (miss : Miss n x) (h : Near 5 x v5) : False := by
  have J := local_test miss h
    [⟨0,1,-1,-1⟩,⟨0,1,-1,1⟩,⟨0,1,1,-1⟩,
     ⟨0,1,1,1⟩,⟨1,0,-1,-1⟩,⟨1,0,1,1⟩]
    [v5,v6,⟨0,0,0,1⟩,⟨0,0,1,0⟩] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at J
  rcases J with ⟨w,rfl|rfl|rfl|rfl,hw⟩
  · exact exclude miss h hw (fun k => (stages miss.1 k).r5) ⟨0,1,0,0⟩ (by decide) (by decide)
  · have hh : Near 5 x v6 := by
      obtain ⟨l,E,rfl⟩ := h
      apply Near.of_dvd (1*l) <;> simp only [mix,v5,v6] <;> omega
    exact exclude miss hh hw (fun k => (stages miss.1 k).r6) ⟨1,0,0,0⟩ (by decide) (by decide)
  · obtain ⟨l,E,rfl⟩ := hw
    exact dead miss h (by simp [mix]) (by simp [mix]) (by simp [mix])
  · obtain ⟨l,E,rfl⟩ := hw
    have hh := h.map cd (fun _ _ _ _ => rfl)
    exact dead miss.cd hh (by simp [cd,mix]) (by simp [cd,mix]) (by simp [cd,mix])

theorem caseD (miss : Miss n x) (h : Near 5 x v7) : False := by
  have J := local_test miss h
    [⟨1,-1,-1,0⟩,⟨1,-1,0,-1⟩,⟨1,-1,0,1⟩,
     ⟨1,-1,1,0⟩,⟨1,0,-1,-1⟩,⟨1,0,-1,1⟩,⟨1,1,1,0⟩]
    [v7] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at J
  rcases J with ⟨w,rfl,hw⟩
  · exact exclude miss h hw (fun k => (stages miss.1 k).r7) ⟨1,0,0,0⟩ (by decide) (by decide)

theorem caseE (miss : Miss n x) (h : Near 5 x v8) : False := by
  have J := local_test miss h
    [⟨0,1,-1,-1⟩,⟨0,1,-1,1⟩,⟨0,1,1,-1⟩,
     ⟨1,-1,-1,0⟩,⟨1,-1,0,-1⟩,⟨1,0,1,1⟩,⟨1,1,0,1⟩]
    [v8] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at J
  rcases J with ⟨w,rfl,hw⟩
  · exact exclude miss h hw (fun k => (stages miss.1 k).r8) ⟨0,0,0,1⟩ (by decide) (by decide)

theorem caseF (miss : Miss n x) (h : Near 5 x v10) : False := by
  have J := local_test miss h
    [⟨0,1,1,1⟩,⟨1,-1,0,-1⟩,⟨1,-1,0,1⟩,
     ⟨1,0,-1,-1⟩,⟨1,0,1,-1⟩,⟨1,1,0,1⟩]
    [v9,v10] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at J
  rcases J with ⟨w,rfl|rfl,hw⟩
  · have hh : Near 5 x v9 := by
      obtain ⟨l,E,rfl⟩ := h
      apply Near.of_dvd (2*l) <;> simp only [mix,v10,v9] <;> omega
    exact exclude miss hh hw (fun k => (stages miss.1 k).r9) ⟨0,0,0,1⟩ (by decide) (by decide)
  · exact exclude miss h hw (fun k => (stages miss.1 k).r10) ⟨0,0,1,0⟩ (by decide) (by decide)

end Erdos338.Binary.TenB
