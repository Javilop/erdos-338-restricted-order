import BinaryFive
import Mathlib.NumberTheory.SumFourSquares

/-!
The exit from the two diagonal patterns of the reflection argument.
All coordinates here are integers. In particular signs can be changed
freely and any unused coordinate may be zero.
-/

namespace Erdos338.Binary.Five
set_option autoImplicit false

/- A cross pair transforms to two coordinates of weight five.
   Each new coordinate has the parity of the old one in the same block. -/
private theorem divide_pair {u v : ℤ} (h : 5 ∣ u^2+v^2) :
    ∃ r s : ℤ, u^2+v^2 = 5*(r^2+s^2) ∧ r%2=u%2 ∧ s%2=v%2 := by
  have aux (w : ℤ) (hw : 5 ∣ u+2*w) :
      ∃ r s : ℤ, u^2+w^2 = 5*(r^2+s^2) ∧ r%2=u%2 ∧ s%2=w%2 := by
    obtain ⟨r, hr⟩ := hw
    obtain ⟨s, hs⟩ : 5 ∣ 2*u-w := by omega
    refine ⟨r,s,?_,by omega,by omega⟩
    rw [show u = r+2*s by omega, show w = 2*r-s by omega]
    ring
  have hp : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  have he : 5 ∣ (u+2*v)*(u-2*v) := by
    rw [show (u+2*v)*(u-2*v) = u^2+v^2-5*v^2 by ring]
    exact dvd_sub h (dvd_mul_right _ _)
  rcases hp.dvd_or_dvd he with h₁|h₂
  · exact aux v h₁
  · obtain ⟨r,s,e,p,q⟩ := aux (-v) (by omega)
    rw [neg_sq] at e
    exact ⟨r,s,e,p,by omega⟩

private theorem from_cross {a b c d : ℤ} (h : Cross a b c d) :
    ∃ x y z w : ℤ, a^2+b^2+c^2+d^2 = x^2+5*y^2+(z^2+5*w^2) ∧
      (Mixed a b c d → x%2=y%2 ∧ z%2=w%2) := by
  rcases h with h|h|h|h <;> obtain ⟨u,v,e,p,q⟩ := divide_pair h
  · exact ⟨b,u,d,v,by linarith,by unfold Mixed; omega⟩
  · exact ⟨b,u,c,v,by linarith,by unfold Mixed; omega⟩
  · exact ⟨a,u,d,v,by linarith,by unfold Mixed; omega⟩
  · exact ⟨a,u,c,v,by linarith,by unfold Mixed; omega⟩

private theorem mixed_cross {a b c d n : ℤ}
    (h : a^2+b^2+c^2+d^2 = 2*n) (hm : Mixed a b c d) (hc : Cross a b c d) :
    RepresentsTwo 2 2 3 n := by
  obtain ⟨x,y,z,w,he,parities⟩ := from_cross hc
  obtain ⟨hx,hz⟩ := parities hm
  obtain ⟨r,hr⟩ : 2 ∣ x-y := by omega
  obtain ⟨s,hs⟩ : 2 ∣ z-w := by omega
  refine ⟨r,y,s,w,?_⟩
  have e := he.symm.trans h
  rw [show x = 2*r+y by omega, show z = 2*s+w by omega] at e
  unfold value
  linarith

private theorem parity (x : ℤ) : x^2 % 4 = x % 2 := by
  rcases (show 2 ∣ x ∨ 2 ∣ x-1 by omega) with ⟨k,h⟩|⟨k,h⟩
  · have e : x^2 = 4*k^2 := by rw [h]; ring
    omega
  · have e : x^2 = 4*(k^2+k)+1 := by rw [show x = 2*k+1 by omega]; ring
    omega

private theorem four_nat (m : ℕ) :
    ∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = (m : ℤ) := by
  obtain ⟨x,y,z,w,h⟩ := Nat.sum_four_squares m
  exact ⟨x,y,z,w,by exact_mod_cast h⟩

private theorem mixed_exists (n : ℕ) (hn : n%2 = 1) :
    ∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = 2*n ∧ Mixed x y z w := by
  obtain ⟨x,y,z,w,h⟩ := four_nat (2*n)
  push_cast at h
  have hm : Mixed x y z w ∨ Mixed x z y w ∨ Mixed x w y z := by
    have sq (u : ℤ) : u^2 ≡ u%2 [ZMOD 4] := by
      change u^2 % 4 = (u%2) % 4
      rw [parity]
      omega
    have e := (((sq x).add (sq y)).add (sq z)).add (sq w)
    change (x^2+y^2+z^2+w^2)%4 = (x%2+y%2+z%2+w%2)%4 at e
    rw [h] at e
    have exactSum : x%2+y%2+z%2+w%2 = 2 := by omega
    clear e
    unfold Mixed
    omega
  rcases hm with he|he|he
  · exact ⟨x,y,z,w,h,he⟩
  · exact ⟨x,z,y,w,by linarith,he⟩
  · exact ⟨x,w,y,z,by linarith,he⟩

private theorem prime_coords {p : ℕ} (hp : p.Prime) :
    ∃ s a b c : ℕ, 0 < s ∧ 0 < a ∧ s^2+a^2+b^2+c^2 = p := by
  obtain ⟨x,y,z,w,h⟩ := Nat.sum_four_squares p
  have ns (i : ℕ) : i^2 ≠ p := by
    intro hi
    have hpi : p ∣ i := hp.dvd_of_dvd_pow (n := 2) (by rw [hi])
    have pi := Nat.le_of_dvd (show 0 < i by
      have hh := hp.pos
      by_contra! hle
      rw [show i = 0 by omega] at hi
      norm_num at hi
      omega) hpi
    nlinarith [hp.two_le]
  have alt (i : ℕ) : 0 < i ∨ i^2 = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · exact Or.inr rfl
    · exact Or.inl hi
  have pp : (0 < x ∧ 0 < y) ∨ (0 < x ∧ 0 < z) ∨ (0 < x ∧ 0 < w) ∨
      (0 < y ∧ 0 < z) ∨ (0 < y ∧ 0 < w) ∨ (0 < z ∧ 0 < w) := by
    have xx := ns x
    have yy := ns y
    have zz := ns z
    have ww := ns w
    have hx := alt x
    have hy := alt y
    have hz := alt z
    have hw := alt w
    omega
  rcases pp with ⟨hs,ha⟩|⟨hs,ha⟩|⟨hs,ha⟩|⟨hs,ha⟩|⟨hs,ha⟩|⟨hs,ha⟩
  · exact ⟨x,y,z,w,hs,ha,h⟩
  · exact ⟨x,z,y,w,hs,ha,by omega⟩
  · exact ⟨x,w,y,z,hs,ha,by omega⟩
  · exact ⟨y,z,x,w,hs,ha,by omega⟩
  · exact ⟨y,w,x,z,hs,ha,by omega⟩
  · exact ⟨z,w,x,y,hs,ha,by omega⟩

/-- For a multiplier of absolute value greater than one, factor off
a prime and choose a four-square decomposition with two positive roots. -/
private theorem factor {m : ℤ} (hm : 1 < m^2) :
    ∃ p q s a b c : ℤ, s^2+a^2+b^2+c^2 = p ∧ p*q=m ∧
      0 < s ∧ 0 < a ∧ 0 ≤ b ∧ 0 ≤ c := by
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (n := m.natAbs) (by
    intro h
    have e := Int.natAbs_sq m
    rw [h] at e
    norm_num at e
    omega)
  obtain ⟨q,hq⟩ : (p : ℤ) ∣ m := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_natCast] using hdiv
  obtain ⟨s,a,b,c,hs,ha,he⟩ := prime_coords hp
  exact ⟨p,q,s,a,b,c,by exact_mod_cast he,hq.symm,by omega,by omega,by omega,by omega⟩

/-- For d = 0 the outer coordinates are both even and the inner ones
both odd. For d = 1 all four coordinates are nonzero. -/
private theorem escape {m : ℤ} (hm : 1 < m^2) (ho : m%2 = 1)
    (d : ℤ) (hd : d=0 ∨ d=1) :
    ∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = (2+d)*m^2 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      (d=0 → Mixed x w y z) ∧ (d=1 → w ≠ 0) := by
  obtain ⟨p,q,s,a,b,c,hp,hq,hs,ha,hb,hc⟩ := factor hm
  let T := a+b+d*c
  have pos : 0 < T := by unfold T; rcases hd with rfl|rfl <;> norm_num <;> omega
  have hq' : q ≠ 0 := by
    intro h
    rw [h,mul_zero] at hq
    omega
  refine ⟨-2*(q*s*T),m-2*(q*a*T),m-2*(q*b*T),d*m-2*(q*c*T),?_,?_,by omega,
    by omega,?_,?_⟩
  · rw [← hq,← hp]
    unfold T
    rcases hd with rfl|rfl <;> ring
  · exact mul_ne_zero (by decide) (mul_ne_zero (mul_ne_zero hq' hs.ne') pos.ne')
  · intro h
    rw [h,zero_mul]
    unfold Mixed
    omega
  · intro h
    rw [h,one_mul]
    omega

private theorem escape_f {m : ℤ} (hm : 1 < m^2) :
    ∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = 3*m^2 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 := by
  rcases (show 2 ∣ m ∨ m%2 = 1 by omega) with ⟨t,rfl⟩|ho
  · have ht : t ≠ 0 := by
      intro he
      simp [he] at hm
    exact ⟨3*t,t,t,t,by ring,mul_ne_zero (by decide) ht,ht,ht,ht⟩
  · obtain ⟨x,y,z,w,he,hx,hy,hz,_,hw⟩ := escape hm ho 1 (Or.inr rfl)
    exact ⟨x,y,z,w,by simpa using he,hx,hy,hz,hw rfl⟩

theorem f_of_obstruction (n : ℕ) (hn : n ≠ 3)
    (obstruct : (∀ a b c d : ℤ, a^2+b^2+c^2+d^2 = (n : ℤ) → ¬ Cross a b c d) →
      ∀ {x y z w : ℤ}, x^2+y^2+z^2+w^2 = (n : ℤ) →
        (∃ m : ℤ, (n : ℤ) = 3*m^2) ∧ (x=0 ∨ y=0 ∨ z=0 ∨ w=0)) :
    RepresentsTwo 1 0 5 n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn'
  · exact ⟨0,0,0,0,by norm_num [value]⟩
  by_contra fail
  have bad (a b c d : ℤ) (e : a^2+b^2+c^2+d^2 = (n : ℤ)) : ¬ Cross a b c d := by
    intro hc
    obtain ⟨x,y,z,w,he,_⟩ := from_cross hc
    apply fail
    exact ⟨x,y,z,w,by simpa [value] using he.symm.trans e⟩
  obtain ⟨a,b,c,d,he⟩ := four_nat n
  obtain ⟨m,hm⟩ := (obstruct bad he).1
  obtain ⟨x,y,z,w,h,hx,hy,hz,hw⟩ := escape_f (m := m) (by omega)
  exact (obstruct bad (h.trans hm.symm)).2.elim hx
    (fun h => h.elim hy (fun h' => h'.elim hz hw))

theorem g_of_obstruction (f : ∀ t : ℕ, t ≠ 3 → RepresentsTwo 1 0 5 t)
    (n : ℕ) (hn : n ≠ 1)
    (obstruct : (∀ a b c d : ℤ, a^2+b^2+c^2+d^2 = 2*n → Mixed a b c d → ¬ Cross a b c d) →
      ∀ {x y z w : ℤ}, x^2+y^2+z^2+w^2 = 2*n → Mixed x y z w →
        (∃ m : ℤ, 2*n = 2*m^2) ∧ ((x=0 ∧ y=0) ∨ (z=0 ∧ w=0))) :
    RepresentsTwo 2 2 3 n := by
  rcases (show 2 ∣ n ∨ n%2 = 1 by omega) with ⟨t,rfl⟩|ho
  · by_cases ht : t = 3
    · exact ⟨0,1,0,1,by norm_num [value,ht]⟩
    obtain ⟨x,y,z,w,he⟩ := f t ht
    refine ⟨x-y,2*y,z-w,2*w,?_⟩
    push_cast
    rw [← he]
    unfold value
    ring
  by_contra fail
  have bad (a b c d : ℤ) (e : a^2+b^2+c^2+d^2 = 2*n) (hm : Mixed a b c d) :
      ¬ Cross a b c d := fun hc => fail (mixed_cross e hm hc)
  obtain ⟨a,b,c,d,he,hp⟩ := mixed_exists n ho
  obtain ⟨m,hm⟩ := (obstruct bad he hp).1
  have odd : m%2 = 1 := by
    have := parity m
    omega
  obtain ⟨x,y,z,w,e,hx,hy,_,mix,_⟩ := escape (m := m) (by omega) odd 0 (Or.inl rfl)
  have he' : x^2+w^2+y^2+z^2 = 2*n := by linarith
  rcases (obstruct bad he' (mix rfl)).2 with h|h
  · exact hx h.1
  · exact hy h.1

end Erdos338.Binary.Five
