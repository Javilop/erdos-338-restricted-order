import BinaryTenBRows2

/-! Local obstructions. Each small certificate gives signed triples whose
reflections would be successful whenever integral. The surviving residues
are computed over four copies of Fin 3 by kernel evaluation. -/
namespace Erdos338.Binary.TenB
set_option autoImplicit false
variable {n : ℤ} {x v : V}

abbrev Accept (x v : V) := ∃ i : Fin 3,
  3 ∣ x.a-(i.val:ℤ)*v.a ∧ 3 ∣ x.b-(i.val:ℤ)*v.b ∧
  3 ∣ x.c-(i.val:ℤ)*v.c ∧ 3 ∣ x.d-(i.val:ℤ)*v.d

abbrev Test (v : V) (hs vs : List V) :=
  (∀ h ∈ hs, Strike v h) ∧ ∀ a b c d : Fin 3,
    let y : V := ⟨a.val,b.val,c.val,d.val⟩
    (∀ h ∈ hs, ¬3 ∣ dot y h) → ∃ w ∈ vs, Accept y w

private def trit (t : ℤ) : Fin 3 := ⟨(t%3).toNat,by omega⟩

private theorem trit_eq (t : ℤ) : ((trit t).val : ℤ) = t%3 := by
  simp only [trit]
  omega

theorem local_test (miss : Miss n x) (h5 : Near 5 x v)
    (hs vs : List V) (cert : Test v hs vs) : ∃ w ∈ vs, Near 3 x w := by
  let y : V := ⟨(trit x.a).val,(trit x.b).val,(trit x.c).val,(trit x.d).val⟩
  have he : x = mix 1 y 3 ⟨x.a/3,x.b/3,x.c/3,x.d/3⟩ := by
    cases x
    simp only [y,mix,trit_eq,V.mk.injEq]
    omega
  have ht (h : V) (hh : h ∈ hs) : ¬3 ∣ dot y h := by
    intro hy
    apply avoid miss.1 miss.2.1 h5 h (cert.1 h hh)
    rw [he,dot_mix,one_mul]
    exact dvd_add hy (dvd_mul_right _ _)
  obtain ⟨w,hw,i,ha,hb,hc,hd⟩ := cert.2 (trit x.a) (trit x.b) (trit x.c) (trit x.d) ht
  simp only [trit_eq] at ha hb hc hd
  exact ⟨w,hw,Near.of_dvd i.val (by omega) (by omega) (by omega) (by omega)⟩

/-- Two spurious directions in C cannot survive a second reflection.
By symmetry only the case of the last coordinate needs checking. -/
theorem dead (miss : Miss n x) (h5 : Near 5 x v5)
    (a : 3 ∣ x.a) (b : 3 ∣ x.b) (c : 3 ∣ x.c) : False := by
  let h : V := ⟨1,1,1,0⟩
  obtain ⟨k,he⟩ : 3 ∣ dot x h := by simp only [dot,h]; omega
  have ad := miss.2.1.reflect (by decide : dot h h = 3) he
  have hv := h5.up he
  have d₀ := avoid miss.1 ad hv ⟨0,1,-1,1⟩ (by decide +kernel)
  have d₁ := avoid miss.1 ad hv ⟨1,-1,1,0⟩ (by decide +kernel)
  have d₂ := avoid miss.1 ad hv ⟨1,1,0,-1⟩ (by decide +kernel)
  have d₃ := avoid miss.1 ad hv ⟨1,1,0,1⟩ (by decide +kernel)
  simp only [dot,rot,mix,h] at d₀ d₁ d₂ d₃
  clear * - a b c d₀ d₁ d₂ d₃
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e|e|e <;> omega

end Erdos338.Binary.TenB
