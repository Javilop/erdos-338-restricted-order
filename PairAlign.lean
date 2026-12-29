import PairBasis

/-!
Four-sum uniqueness aligns two translated copies of a column. The
first two columns determine a common summand p. Two disjoint links
then force the pair for w to be exactly p and p+d.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair

/-- Four-term sums in P, repetitions allowed, determine the multiset
of the four summands. -/
def B4 (P : ℕ → Prop) : Prop :=
  ∀ {a b c d e f g h : ℕ}, P a → P b → P c → P d → P e → P f → P g → P h →
    a + b + (c + d) = e + f + (g + h) →
    ∀ z, [a,b,c,d].count z = [e,f,g,h].count z

variable {P D : ℕ → Prop}

/-- It will suffice to track any one occurrence through a four-sum identity. -/
private theorem occurs (hp : B4 P) {a b c d e f g h : ℕ}
    (pa : P a) (pb : P b) (pc : P c) (pd : P d)
    (pe : P e) (pf : P f) (pg : P g) (ph : P h)
    (eq : a + b + (c + d) = e + f + (g + h)) :
    a = e ∨ a = f ∨ a = g ∨ a = h := by
  have pos : 0 < [e,f,g,h].count a := by
    rw [← hp pa pb pc pd pe pf pg ph eq a]
    exact List.count_pos_iff.mpr (by simp)
  simpa using List.count_pos_iff.mp pos

theorem uniquePair (hp : B4 P) {a b c d : ℕ} (aP : P a) (bP : P b)
    (cP : P c) (dP : P d) (e : a+b=c+d) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  have := occurs hp aP bP cP dP cP dP cP dP (by omega)
  omega

private theorem againstDouble (hp : B4 P) {a b c d x y : ℕ}
    (pa : P a) (pb : P b) (pc : P c) (pd : P d) (px : P x) (py : P y)
    (ab : a ≠ b) (eq : a+b+(c+d) = 2*(x+y)) : a+b = x+y := by
  have ha := occurs hp pa pb pc pd px py px py (by omega)
  have hb := occurs hp pb pa pc pd px py px py (by omega)
  omega

theorem noAP (hp : B4 P) : NoAP (pairs P) := by
  rintro a b c ⟨i,j,pi,pj,ij,hij⟩ ⟨x,y,px,py,_,hxy⟩ ⟨l,m,pl,pm,_,hlm⟩ eq
  have := againstDouble hp pi pj pl pm px py ij (by omega)
  omega

/-- Comparing two columns with the same positive increment shows that
the two pairs in the first column share a summand. -/
private theorem findStep (hp : B4 P) {a b d : ℕ} (ab : a ≠ b)
    (a₀ : pairs P a) (a₁ : pairs P (a+d))
    (b₀ : pairs P b) (b₁ : pairs P (b+d)) :
    ∃ p, P p ∧ P (p+d) := by
  obtain ⟨x,y,px,py,xy,xa⟩ := a₀
  obtain ⟨s,t,ps,pt,_,sa⟩ := a₁
  obtain ⟨i,j,pi,pj,_,ib⟩ := b₀
  obtain ⟨l,m,pl,pm,_,lb⟩ := b₁
  have hx := occurs hp px py pl pm pi pj ps pt (by omega)
  have hy := occurs hp py px pl pm pi pj ps pt (by omega)
  have common : x=s ∨ x=t ∨ y=s ∨ y=t := by omega
  rcases common with h | h | h | h
  · exact ⟨y,py,show P (y+d) by rwa [show y+d=t by omega]⟩
  · exact ⟨y,py,show P (y+d) by rwa [show y+d=s by omega]⟩
  · exact ⟨x,px,show P (x+d) by rwa [show x+d=t by omega]⟩
  · exact ⟨x,px,show P (x+d) by rwa [show x+d=s by omega]⟩

/-- The same step controls every column. Pad the three-term identity
with a further copy of the upper endpoint of the step. -/
private theorem useStep (hp : B4 P) {a d p : ℕ} (hd : 0 < d)
    (pp : P p) (pq : P (p+d)) (a₀ : pairs P a) (a₁ : pairs P (a+d)) :
    p ≤ a ∧ P (a-p) := by
  obtain ⟨x,y,px,py,_,hx⟩ := a₀
  obtain ⟨s,t,ps,pt,_,hs⟩ := a₁
  have := occurs hp pp pq ps pt px py pq pq (by omega)
  have which : p=x ∨ p=y := by omega
  refine ⟨by omega,?_⟩
  rcases which with h | h
  · rwa [show a-p=y by omega]
  · rwa [show a-p=x by omega]

/-- A summand of w has to occur on the other side of every link. -/
private theorem linkOptions (hp : B4 P) {p d a b x y z : ℕ}
    (pp : P p) (pq : P (p+d)) (a₀ : p ≤ a ∧ P (a-p))
    (b₀ : p ≤ b ∧ P (b-p)) (px : P x) (py : P y)
    (hz : pairs P z) (eq : z+(x+y)=a+b+d) :
    x=p ∨ x=p+d ∨ x=a-p ∨ x=b-p := by
  obtain ⟨s,t,ps,pt,_,st⟩ := hz
  exact occurs hp px py ps pt pp pq a₀.2 b₀.2 (by omega)

theorem align (hp : B4 P) (sub : ∀ s, D s → pairs P s)
    {k w d : ℕ} {u : ℕ → ℕ} (hk : 4 ≤ k) (hw : D w) (hd : 0 < d)
    (cols : ∀ i < k, D (u i) ∧ D (u i+d))
    (grow : ∀ i j, i < j → j < k → 2 * u i < u j)
    (links : ∀ i j, i < j → j < k → j ≤ i+2 → ∃ z, D z ∧ z+w=u i+u j+d) :
    ∃ p, w = 2*p+d ∧ ∀ i < k, p ≤ u i ∧ P (u i-p) := by
  have base (i : ℕ) (hi : i < k) := sub _ (cols i hi).1
  have top (i : ℕ) (hi : i < k) := sub _ (cols i hi).2
  have h01 := grow 0 1 (by decide) (by omega)
  have h12 := grow 1 2 (by decide) (by omega)
  have h23 := grow 2 3 (by decide) (by omega)
  obtain ⟨p,pp,pq⟩ := findStep hp (show u 0 ≠ u 1 by omega)
    (base 0 (by omega)) (top 0 (by omega)) (base 1 (by omega)) (top 1 (by omega))
  have col (i : ℕ) (hi : i < k) := useStep hp hd pp pq (base i hi) (top i hi)
  obtain ⟨z,hz,ez⟩ := links 0 1 (by decide) (by omega) (by decide)
  obtain ⟨t,ht,et⟩ := links 2 3 (by decide) (by omega) (by decide)
  have anchor {x y : ℕ} (px : P x) (py : P y) (xy : x+y=w) : x=p ∨ x=p+d := by
    have low := linkOptions hp pp pq (col 0 (by omega)) (col 1 (by omega))
      px py (sub _ hz) (by omega)
    have high := linkOptions hp pp pq (col 2 (by omega)) (col 3 (by omega))
      px py (sub _ ht) (by omega)
    have bound := (col 0 (by omega)).1
    omega
  obtain ⟨x,y,px,py,ne,eq⟩ := sub w hw
  have ax := anchor px py eq
  have ay := anchor py px (by omega)
  exact ⟨p,by omega,col⟩

end Erdos338.Four.Pair
