import BinaryTenABounds

/-! Odd targets for two copies of [1,0,10]. A pair of like parity whose
sum of squares vanishes modulo five is enough by ten_pair. In its absence
the reflection argument of the preceding modules bounds the norm of every
primitive vector. Here we normalize signs and order in the first block. -/

namespace Erdos338.Binary.TenA
set_option autoImplicit false

variable {a b c d r : ℤ}

private theorem pair (h : Ad a b c d) (ha : a%5 ≠ 0) (hb : b%5 ≠ 0) :
    b%5=a%5 ∨ (-b)%5=a%5 := by
  by_contra hn
  apply h.hit
  rcases (show a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega) with H|H|H|H <;>
    rcases (show b%5=1 ∨ b%5=2 ∨ b%5=3 ∨ b%5=4 by omega) with K|K|K|K <;> omega

private theorem normalized (h : Ad a b c d) (hb : b%5=a%5)
    (hc : c%5=0 ∨ c%5=a%5) : Small a b c d := by
  rcases normalizeTail h rfl hb with hd|hd
  · rcases hc with hc|hc
    · exact smallX h rfl hb hc hd
    · exact smallY h rfl hb hc hd
  · suffices H : Small a b c (-d) by simpa only [Small,Int.dvd_neg,neg_sq] using H
    rcases hc with hc|hc
    · exact smallX h.nd rfl hb hc hd
    · exact smallY h.nd rfl hb hc hd

private theorem firstPair (h : Ad a b c d) (ha : a%5 ≠ 0) (hb : b%5=a%5) :
    Small a b c d := by
  by_cases hc : c%5=0
  · exact normalized h hb (.inl hc)
  rcases pair h.bc ha hc with e|e
  · exact normalized h hb (.inr e)
  · simpa only [Small,Int.dvd_neg,neg_sq] using normalized h.nc hb (.inr e)

private theorem ordered (h : Ad a b c d) (ha : a%5 ≠ 0) (hb : b%5 ≠ 0) :
    Small a b c d := by
  rcases pair h ha hb with e|e
  · exact firstPair h ha e
  · simpa only [Small,Int.dvd_neg,neg_sq] using firstPair h.nb ha e

theorem normBound (h : Ad a b c d) : Small a b c d := by
  by_cases ha : a%5=0
  · have hb : b%5≠0 := by intro he; exact h.hit (by omega)
    have hc : c%5≠0 := by intro he; exact h.bc.hit (by omega)
    obtain ⟨t,ht,hu,hv,hw,he⟩ := ordered h.sw.bc hb hc
    exact ⟨t,hv,ht,hu,hw,by linarith⟩
  by_cases hb : b%5=0
  · have hc : c%5≠0 := by intro he; exact h.sw.bc.hit (by omega)
    obtain ⟨t,ht,hu,hv,hw,he⟩ := ordered h.bc ha hc
    exact ⟨t,ht,hv,hu,hw,by linarith⟩
  exact ordered h ha hb

end Erdos338.Binary.TenA

namespace Erdos338.Binary
set_option autoImplicit false

theorem ten_A {n a b c d : ℤ} (large : 43 < n) (eq : a^2+b^2+c^2+d^2=n)
    (par : a%2=b%2 ∧ b%2=c%2 ∧ c%2≠d%2)
    (prim : ∀ t : ℤ, t ∣ a → t ∣ b → t ∣ c → t ∣ d → t ∣ 1) :
    RepresentsTwo 1 0 10 n := by
  subst n
  by_contra bad
  obtain ⟨t,ha,hb,hc,hd,he⟩ := TenA.normBound (a:=a) (b:=b) (c:=c) (d:=d) ⟨par,bad⟩
  have ht := Int.natAbs_dvd_natAbs.mpr (prim t ha hb hc hd)
  have ht' := Nat.le_of_dvd (by decide : 0 < (1:ℤ).natAbs) ht
  have hh : t.natAbs ≤ 1 := ht'
  rcases (show t=0 ∨ t=1 ∨ t= -1 by omega) with h|h|h <;>
    subst t <;> norm_num at he <;> omega

end Erdos338.Binary
