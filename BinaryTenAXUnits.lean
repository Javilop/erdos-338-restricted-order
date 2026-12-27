import BinaryTenAYLift

/-! An X profile with fourth coordinate nonzero modulo five and third
coordinate nonzero modulo three has norm 43a² or 31a². No primitivity
assumption is needed for these intermediate vectors. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

theorem line1 (h : Ad a a c d) (ha : a%5=r) (hc : c%5=0)
    (hd : d%5=r) (hv : 3 ∣ a-c-d) : a=c+d := by
  obtain ⟨u,hu⟩ := hv
  obtain ⟨H,ha',hc',_⟩ := mix1 h ha hc hd hu
  have E := anyX H ha' ha hc'
  omega

private theorem line2 (h : Ad a a c d) (ha : a%5=r) (hc : c%5=0)
    (hd : d%5=(2*r)%5) (hv : 3 ∣ a-c-d) : c=a+2*d := by
  obtain ⟨u,hu⟩ := hv
  obtain ⟨H,ha',hc',_⟩ := mix2 h ha hc hd hu
  have E := anyX H ha' ha hc'
  omega

private theorem turnX (h : Ad a a c d) (ha : a%5=r) (hc : c%5=0)
    (hd : d%5=r ∨ d%5=(2*r)%5) (hz : ¬3 ∣ c) :
    ∃ k : ℤ, a+a-d=3*k ∧ Ad (a-2*k) (a-2*k) c (d+2*k) := by
  have E := (unitX h ha ha hc hd).2.2.mpr hz
  obtain ⟨k,hk⟩ : 3 ∣ a+a-d := by clear * - E; omega
  refine ⟨k,hk,?_⟩
  have H := (h.nd.turn (show a+a+ -d=3*k by omega)).nd
  rw [show -(-d-2*k)=d+2*k by ring] at H
  exact H

theorem reach1 (h : Ad a a c d) (ha : a%5=r) (hc : c%5=0)
    (hd : d%5=r) (hz : ¬3 ∣ c) :
    d= -4*a ∧ (c=5*a ∨ c= -5*a) := by
  obtain ⟨k,hk,H⟩ := turnX h ha hc (.inl hd) hz
  have h0 : (d+2*k)%5=0 := by omega
  have he := (zeroX H rfl rfl hc h0).2.1.resolve_left hz
  have h1 := exactXD H rfl rfl hc h0 he
  rcases (orientX h ha ha hc (.inl hd) hz).1 with hv|hv
  · have := line1 h ha hc hd hv
    omega
  · have := line1 h.nc ha (by omega) hd hv
    omega

private theorem either2 (h : Ad a a c d) (ha : a%5=r) (hc : c%5=0)
    (hd : d%5=(2*r)%5) (hz : ¬3 ∣ c) :
    c=a+2*d ∨ -c=a+2*d := by
  rcases (orientX h ha ha hc (.inr hd) hz).1 with hv|hv
  · exact .inl (line2 h ha hc hd hv)
  · exact .inr (line2 h.nc ha (by omega) hd hv)

theorem reach2 (h : Ad a a c d) (ha : a%5=r) (hc : c%5=0)
    (hd : d%5=(2*r)%5) (hz : ¬3 ∣ c) :
    d=2*a ∧ (c=5*a ∨ c= -5*a) := by
  obtain ⟨k,hk,H⟩ := turnX h ha hc (.inr hd) hz
  have he := either2 h ha hc hd hz
  have he' := either2 H (r:=r) (by omega) hc (by omega) hz
  have hne : a+d ≠ 0 := by
    intro heq
    exact h.hit (by clear * - heq ha hd; omega)
  clear * - he he' hne hk
  omega

end Erdos338.Binary.TenA
