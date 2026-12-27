import BinaryRep
import BinaryTenPair
import Mathlib.Tactic.LinearCombination

/-!
For the double of [2,0,5], put the distinguished coordinate first.
We need only that the last three coordinates have the same parity.
The initial vector is primitive but its reflections need not be.
-/
namespace Erdos338.Binary.TenB
set_option autoImplicit false

structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def dot (x y : V) := x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d

def mix (s : ℤ) (x : V) (t : ℤ) (y : V) : V :=
  ⟨s*x.a+t*y.a,s*x.b+t*y.b,s*x.c+t*y.c,s*x.d+t*y.d⟩

def rot (x h : V) (t : ℤ) := mix 1 x (-2*t) h

/-- The reflection in a signed triple, computed modulo five. -/
def up (x h : V) := mix 1 x (dot x h) h

def Ad (n : ℤ) (x : V) :=
  dot x x = n ∧ x.b%2=x.c%2 ∧ x.c%2=x.d%2

def Prim (x : V) :=
  ∀ t : ℤ, t ∣ x.a → t ∣ x.b → t ∣ x.c → t ∣ x.d → t ∣ 1

abbrev Hit (x : V) :=
  5 ∣ x.a^2+x.b^2 ∨ 5 ∣ x.a^2+x.c^2 ∨ 5 ∣ x.a^2+x.d^2

def Bad (n : ℤ) := ∀ ⦃x : V⦄, Ad n x → ¬Hit x

/-- A projective congruence, allowing the multiplier to be zero. -/
def Near (m : ℤ) (x v : V) := ∃ l : ℤ, ∃ E : V, x = mix l v m E

variable {n m t : ℤ} {x h v : V}

theorem dot_mix (s : ℤ) (x : V) (t : ℤ) (y z : V) :
    dot (mix s x t y) z = s*dot x z+t*dot y z := by
  unfold mix dot
  dsimp only
  ring

theorem dot_comm (x y : V) : dot x y = dot y x := by unfold dot; ring

theorem Near.of_dvd (l : ℤ) (a : m ∣ x.a-l*v.a) (b : m ∣ x.b-l*v.b)
    (c : m ∣ x.c-l*v.c) (d : m ∣ x.d-l*v.d) : Near m x v := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  obtain ⟨C,hc⟩ := c
  obtain ⟨D,hd⟩ := d
  refine ⟨l,⟨A,B,C,D⟩,?_⟩
  cases x
  simp only [mix,V.mk.injEq] at *
  omega

theorem Ad.reflect (ad : Ad n x) (q : dot h h=3) (ht : dot x h=3*t) :
    Ad n (rot x h t) := by
  obtain ⟨e,bc,cd⟩ := ad
  refine ⟨?_,?_⟩
  · unfold rot
    rw [dot_mix, dot_comm x, dot_mix, dot_comm h (mix ..), dot_mix,
      dot_comm h x, e,ht,q]
    ring
  · simp only [rot,mix]
    simp only [mul_assoc]
    omega

private theorem residue_hit {a b c d l r s : ℤ} (ha : a=l*c+5*r)
    (hb : b=l*d+5*s) (h : 5 ∣ c^2+d^2) : 5 ∣ a^2+b^2 := by
  obtain ⟨z,hz⟩ := h
  refine ⟨l^2*z+2*l*(c*r+d*s)+5*(r^2+s^2),?_⟩
  rw [ha,hb]
  linear_combination l^2*hz

theorem Near.hit (hv : Near 5 x v) (hh : Hit v) : Hit x := by
  obtain ⟨l,e,rfl⟩ := hv
  rcases hh with h|h|h
  · exact Or.inl (residue_hit (l:=l) (r:=e.a) (s:=e.b) rfl rfl h)
  · exact Or.inr (Or.inl (residue_hit (l:=l) (r:=e.a) (s:=e.c) rfl rfl h))
  · exact Or.inr (Or.inr (residue_hit (l:=l) (r:=e.a) (s:=e.d) rfl rfl h))

theorem Near.up (hv : Near 5 x v) (ht : dot x h=3*t) : Near 5 (rot x h t) (up v h) := by
  obtain ⟨l,e,rfl⟩ := hv
  rw [dot_mix] at ht
  obtain ⟨k,hk⟩ : 5 ∣ -2*t-l*dot v h := by omega
  refine ⟨l,mix 1 e k h,?_⟩
  simp only [rot,TenB.up,mix,V.mk.injEq,one_mul]
  rw [show -2*t=l*dot v h+5*k by omega]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

abbrev Strike (v h : V) := dot h h=3 ∧ Hit (up v h)

theorem avoid (bad : Bad n) (ad : Ad n x) (hv : Near 5 x v)
    (h : V) (hh : Strike v h) : ¬3 ∣ dot x h := by
  rintro ⟨t,ht⟩
  exact bad (ad.reflect hh.1 ht) ((hv.up ht).hit hh.2)

/-- A successful pair represents the target. -/
theorem bad_of_failure (no : ¬RepresentsTwo 2 0 5 n) : Bad n := by
  intro x ad hit
  apply no
  obtain ⟨e,bc,cd⟩ := ad
  simp only [dot,← pow_two] at e
  rcases hit with h|h|h <;> obtain ⟨u,v,he,_,_⟩ := five_pair h
  · obtain ⟨r,s,hs⟩ := two_pair cd
    exact ⟨r,u,s,v,by unfold value; linarith⟩
  · obtain ⟨r,s,hs⟩ := two_pair (bc.trans cd)
    exact ⟨r,u,s,v,by unfold value; linarith⟩
  · obtain ⟨r,s,hs⟩ := two_pair bc
    exact ⟨r,u,s,v,by unfold value; linarith⟩

end Erdos338.Binary.TenB
