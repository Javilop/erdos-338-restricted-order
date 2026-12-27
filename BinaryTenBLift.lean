import BinaryTenBBase

/-!
Projective lifting along admissible reflections. A transition from v
along h points to w = R_h(v). Its two test directions g and f identify
the target residue modulo three. A covector u annihilating w extracts
one extra power of three on the original side.
-/
namespace Erdos338.Binary.TenB
set_option autoImplicit false

variable {n m t q l : ℤ} {x h v w y E g f : V}

theorem reflected_error (hx : x = mix l v m E) (hw : w = rot v h q) :
    rot x h t = mix 1 (mix l w m E) (-2*(t-l*q)) h := by
  rw [hx,hw]
  simp only [rot,mix,V.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem Near.reflect (hv : Near 5 x v) (ht : dot x h=3*t)
    (hq : dot v h=3*q) (hw : w=rot v h q) : Near 5 (rot x h t) w := by
  obtain ⟨a,e,he⟩ := hv
  rw [he,dot_mix,hq,show a*(3*q)=3*(a*q) by ring] at ht
  obtain ⟨k,hk⟩ : 5 ∣ -2*(t-a*q) := by omega
  rw [reflected_error he hw,hk]
  refine ⟨a,mix 1 e k h,?_⟩
  simp only [mix,V.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- Two excluded hyperplanes leave a single projective residue in a
two-dimensional space over the field of three elements. -/
abbrev Guides (w h g f : V) :=
  Strike w g ∧ Strike w f ∧
  dot w g%3=1 ∧ dot h g%3=1 ∧ dot w f%3=1 ∧ dot h f%3=2

private theorem residue_line {s r a b k c : ℤ}
    (hu : ¬3 ∣ 1*(s*a+3*k)+r*b)
    (ha : a%3=1) (hb : b%3=c%3) : ¬3 ∣ s+r*c := by
  obtain ⟨i,hi⟩ : 3 ∣ a-1 := by omega
  obtain ⟨j,hj⟩ : 3 ∣ b-c := by omega
  rintro ⟨t,ht⟩
  apply hu
  refine ⟨s*i+k+r*j+t,?_⟩
  linear_combination s*hi+r*hj+ht

theorem guided (bad : Bad n) (ad : Ad n y) (hy5 : Near 5 y w)
    (nl : ¬3 ∣ l) (e : y=mix 1 (mix l w 3 E) t h) (cfg : Guides w h g f) : Near 3 y w := by
  obtain ⟨sg,sf,wg,hg,wf,hf⟩ := cfg
  have eg := avoid bad ad hy5 g sg
  have ef := avoid bad ad hy5 f sf
  rw [e,dot_mix,dot_mix] at eg ef
  have p := residue_line (c := 1) eg wg hg
  have q := residue_line (c := -1) ef wf (by omega)
  obtain ⟨k,hk⟩ : 3 ∣ t := by
    clear * - p q nl
    rcases (show l%3=1 ∨ l%3=2 by omega) with z|z <;> omega
  rw [e,hk]
  refine ⟨l,mix 1 E k h,?_⟩
  simp only [mix,V.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- If the image has the asserted precision, the error is orthogonal
to h modulo three. Multiplication by m is cancelled in the integers,
never modulo three. -/
private theorem divide_error (hm : m≠0) (hx : x=mix l v m E)
    (ht : dot x h=3*t) (hq : dot v h=3*q) (hw : w=rot v h q)
    (hy : Near m (rot x h t) w) (u : V) (hu : dot w u=0) (hu' : ¬3 ∣ dot h u) :
    3 ∣ dot E h := by
  obtain ⟨b,F,hF⟩ := hy
  rw [reflected_error hx hw] at hF
  have he := congrArg (fun z => dot z u) hF
  rw [dot_mix,dot_mix,dot_mix,hu] at he
  rw [hx,dot_mix,hq] at ht
  have hr : 2*dot E h*dot h u = 3*(dot E u-dot F u) := by
    apply mul_left_cancel₀ hm
    linear_combination 2*dot h u*ht - 3*he
  have p : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
  have he' : (3 : ℤ) ∣ 2*dot E h*dot h u := ⟨_,hr⟩
  exact (p.dvd_or_dvd ((p.dvd_or_dvd he').resolve_right hu')).resolve_left (by decide)

def Fixed (n m : ℤ) (v : V) :=
  ∀ ⦃x : V⦄, Ad n x → Near 5 x v → Near 3 x v → Near m x v

def Lift (n m : ℤ) (v h : V) :=
  ∀ ⦃x : V⦄, Ad n x → Near 5 x v → Near 3 x v →
    ∀ (l : ℤ) (E : V), x=mix l v m E → 3 ∣ dot E h

abbrev Certificate (v h w g f u : V) (q : ℤ) :=
  dot h h=3 ∧ dot v h=3*q ∧ w=rot v h q ∧ Guides w h g f ∧
    dot w u=0 ∧ ¬3 ∣ dot h u

theorem lift_of (bad : Bad n) (hm : m≠0) (j : V) (hj : Strike v j) (fw : Fixed n m w)
    (g f u : V) (q : ℤ) (cfg : Certificate v h w g f u q) : Lift n m v h := by
  obtain ⟨hh,hq,hw,guide,hu,hu'⟩ := cfg
  intro x ad x5 x3 l E xe
  obtain ⟨a,e,he⟩ := x3
  obtain ⟨t,ht⟩ : 3 ∣ dot x h := by
    rw [he,dot_mix,hq]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  have ad' := ad.reflect hh ht
  have y5 := x5.reflect ht hq hw
  have nz : ¬3 ∣ a := by
    intro hn
    apply avoid bad ad x5 j hj
    rw [he,dot_mix]
    exact dvd_add (dvd_mul_of_dvd_left hn _) (dvd_mul_right _ _)
  have y3 := guided bad ad' y5 nz (reflected_error he hw) guide
  exact divide_error hm xe ht hq hw (fw ad' y5 y3) u hu hu'

theorem lift_three {a b c : V} (ha : Lift n m v a) (hb : Lift n m v b)
    (hc : Lift n m v c) (old : Fixed n m v)
    (span : ∀ E : V, 3 ∣ dot E a → 3 ∣ dot E b → 3 ∣ dot E c → Near 3 E v) :
    Fixed n (3*m) v := by
  intro x ad x5 x3
  obtain ⟨l,E,xe⟩ := old ad x5 x3
  obtain ⟨e,F,hF⟩ := span E (ha ad x5 x3 l E xe) (hb ad x5 x3 l E xe)
    (hc ad x5 x3 l E xe)
  refine ⟨l+m*e,F,?_⟩
  rw [xe,hF]
  simp only [mix,V.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

end Erdos338.Binary.TenB
