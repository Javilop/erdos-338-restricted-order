import BadFlower
import Equality

/-!
A graph criterion for the equality of ordinary and restricted orders.
The graph is given only a set of pair sums. No individual row is queried.
Four is independent of h. See Three.lean for sharpness.
-/
set_option autoImplicit false
namespace Erdos338.Four
open Overlap
open scoped Classical
noncomputable section

variable {A : Set ℕ} {h m a b c d : ℕ} {x : ℕ → ℕ}

/-- A total submitted to the test must come from a positive word with a repetition. -/
def collision (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ R : Multiset ℕ, (∀ a ∈ R, a ∈ A ∧ 0 < a) ∧ R.card ≤ h ∧ ¬ R.Nodup ∧ R.sum = n

/-- Only the pair-sum support of the input is visible. -/
def edge (x : ℕ → ℕ) (m u v : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < m ∧ x i + x j = u + v

def tetrahedron (A : Set ℕ) (h : ℕ) (x : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧
    a ∈ resSumset A h ∧ b ∈ resSumset A h ∧ c ∈ resSumset A h ∧ d ∈ resSumset A h ∧
    edge x m a b ∧ edge x m a c ∧ edge x m b c ∧
    edge x m a d ∧ edge x m b d ∧ edge x m c d

/-- The extension of a finite increasing list past its m-th term is immaterial. -/
def test (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, collision A h (x i)) → tetrahedron A h x m

def answer (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ test A h

/-- The largest label in an increasing pair determines a scale interval [t,5t/4). -/
private theorem large {v i j : ℕ}
    (gap : ∀ i j, i < j → 4*x i < x j)
    (lt : i < j) (eq : x i + x j = c+d) (cd : c < d)
    (vc : v ≤ c) (e : edge x m v d) :
    ∃ r, r < j ∧ x r + x j = v + d := by
  obtain ⟨r,s,rs,_,p⟩ := e
  have := gap i j lt
  have := gap r s rs
  rcases lt_trichotomy s j with z|z|z
  · have := gap s j z
    omega
  · exact ⟨r,z ▸ rs,z ▸ p⟩
  · have := gap j s z
    omega

/-- A sum of three input labels determines all three, including multiplicities. -/
private theorem hit {i j r p q s : ℕ} (gap : ∀ i j, i < j → 4*x i < x j)
    (ne : r ≠ s) (eq : x i + x j + x r = x p + x q + x s) : r = p ∨ r = q := by
  let L : Multiset ℕ := {i,j,r}
  let R : Multiset ℕ := {p,q,s}
  have same : L = R := by
    refine equal_indices (n := 3) (by decide) gap (by decide) ?_ ?_ ?_
    · simp [L]
    · simp [R]
    · simp [L,R,add_assoc] at eq ⊢
      omega
  have belongs : r ∈ L := by simp [L]
  rw [same] at belongs
  simpa [R,ne] using belongs

/-- Each K4 on a sufficiently lacunary input uses the largest label it touches
as its largest vertex. All six edge witnesses may be chosen independently. -/
theorem recover (gap : ∀ i j, i < j → 4*x i < x j)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (eab : edge x m a b) (eac : edge x m a c) (ebc : edge x m b c)
    (ead : edge x m a d) (ebd : edge x m b d) (ecd : edge x m c d) :
    ∃ i < m, x i = d := by
  obtain ⟨t,M,tM,Mm,z⟩ := ecd
  obtain ⟨r,_,u⟩ := large gap tM z cd (ab.trans bc).le ead
  obtain ⟨s,_,v⟩ := large gap tM z cd bc.le ebd
  obtain ⟨i,j,_,_,e⟩ := eab
  obtain ⟨p,q,pq,_,f⟩ := eac
  obtain ⟨l,w,_,_,g⟩ := ebc
  have rt : r ≠ t := by rintro rfl; omega
  have ts : t ≠ s := by rintro rfl; omega
  have rs : r ≠ s := by rintro rfl; omega
  have pt := hit (i:=i) (j:=j) (p:=p) (q:=q) gap ts
    (show x i + x j + x t = x p + x q + x s by omega)
  have pr := hit (i:=l) (j:=w) (p:=p) (q:=q) gap rs
    (show x l + x w + x r = x p + x q + x s by omega)
  have ac : x r + x t = a + c := by
    rcases pr with rfl|rfl <;> rcases pt with rfl|rfl <;> omega
  exact ⟨M,Mm,by omega⟩

theorem forward (hr : HasRestrictedOrder A h) : test A h := by
  obtain ⟨N,lift⟩ := Filter.eventually_atTop.mp hr
  refine ⟨N+4,?_⟩
  intro x mono _
  have ok (i : ℕ) (p : N ≤ i) : x i ∈ resSumset A h := lift _ (p.trans (mono.id_le i))
  refine ⟨x N,x (N+1),x (N+2),x (N+3),mono (by omega),mono (by omega),mono (by omega),
    ok _ (by omega),ok _ (by omega),ok _ (by omega),ok _ (by omega),?_,?_,?_,?_,?_,?_⟩
  all_goals exact ⟨_,_,by omega,by omega,rfl⟩

theorem backward (ho : HasOrder A h) (t : test A h) : HasRestrictedOrder A h := by
  by_contra fail
  obtain ⟨R,P,_,gap,exc⟩ := bad_flower_gap (k:=2) (by decide) ho fail
  let x := mass R P
  have mono : StrictMono x := by
    intro i j ij
    have := gap i j ij
    dsimp [x]
    omega
  have rep (i : ℕ) : collision A h (x i) := by
    have s := exc i
    refine ⟨R+P i,s.allowed,s.size,?_,rfl⟩
    intro nod
    let D : Finset ℕ := ⟨R+P i,nod⟩
    exact s.bad ⟨D,fun a p => (s.allowed a p).1,s.size,(Finset.sum_val D).symm⟩
  obtain ⟨m,law⟩ := t
  obtain ⟨a,b,c,d,ab,bc,cd,_,_,_,good,u,v,w,p,q,r⟩ := law x mono (fun i _ => rep i)
  obtain ⟨i,_,z⟩ := recover (x:=x) gap ab bc cd u v w p q r
  exact (exc i).bad (show x i ∈ resSumset A h from z.symm ▸ good)

theorem at_budget (ho : HasOrder A h) : HasRestrictedOrder A h ↔ test A h :=
  ⟨forward,backward ho⟩

theorem eq_order : ∀ A : Set ℕ, (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ answer A) := by
  intro A ho
  constructor
  · intro he
    have hd := Nat.find_spec ho
    exact ⟨Nat.find ho,hd,fun _ ht => Nat.find_min' ho ht,
      forward (attained_restricted (he.le.trans (basisOrder_le hd)))⟩
  rintro ⟨h,hh,least,t⟩
  refine le_antisymm ((restrictedOrder_le (backward hh t)).trans ?_) (ordinary_le_restricted A)
  exact le_iInf fun n => le_iInf fun hn => ENat.natCast_le_natCast.mpr (least n hn)

end
end Erdos338.Four
