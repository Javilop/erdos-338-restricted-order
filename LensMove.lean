import LensRank

/-! A move either gives one original vertex, or gives all four vertices
without asking for any membership bit in the second column. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
variable {A : Set ℕ} {P Q H : ℕ → Prop} {m r N : ℕ} {x : ℕ → ℕ}

structure Supply (A : Set ℕ) (P Q H : ℕ → Prop) : Prop where
  route : ∀ {n}, collision A 3 n →
    n ∈ resSumset A 3 ∨ ∃ i, label P i ∧ n = row i
  left : ∀ {i}, 0 < i → ¬P i → ¬H i → row i ∈ resSumset A 3
  right : ∀ {i}, P i → ¬Q i → row i ∈ resSumset A 3

private theorem reflect (sup : Supply A P Q H) (even : allEven P) (ok : safe P)
    {i j k l a b c d : ℕ}
    (ij : i < j) (jk : j < k) (kl : k < l) (lm : l < m)
    (u : x i = row a) (v : x j = row b) (w : x k = row c) (z : x l = row d)
    (pa : label P a) (pb : P b) (pc : P c) (pd : P d)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (close : d ≤ a+b+c) (clear : ¬ doubleMix P H (a+b+c+d)) :
    tetrahedron A 3 x m := by
  let s := (a+b+c+d)/2
  have ea : a%2 = 0 := by
    rcases pa with eq | ha
    · simp [eq]
    · exact even _ ha
  have eb := even b pb
  have ec := even c pc
  have ed := even d pd
  have hs : 2*s = a+b+c+d := by unfold s; omega
  have serve (e : ℕ) (el : e ≤ d) (pe : label P e) : row (s-e) ∈ resSumset A 3 := by
    have ne : ¬ label P (s-e) := fun hu =>
      ok a b c d pa pb pc pd ab bc cd _ _ pe hu (by omega)
    have pos : 0 < s-e := Nat.pos_of_ne_zero (fun he => ne (Or.inl he))
    exact sup.left pos (fun h => ne (Or.inr h)) (fun h => clear ⟨_,_,h,pe,by omega⟩)
  refine ⟨row (s-d),row (s-c),row (s-b),row (s-a),?_,?_,?_,
    serve _ le_rfl (Or.inr pd),serve _ cd.le (Or.inr pc),
    serve _ (bc.trans cd).le (Or.inr pb),serve _ (by omega) pa,
    ⟨i,j,ij,by omega,?_⟩,⟨i,k,ij.trans jk,by omega,?_⟩,⟨i,l,by omega,lm,?_⟩,
    ⟨j,k,jk,by omega,?_⟩,⟨j,l,jk.trans kl,lm,?_⟩,⟨k,l,kl,lm,?_⟩⟩
  all_goals unfold row at *; omega

private def lower (i : Fin (r+1)) : Fin (2*r+2) := ⟨2*i.val,by omega⟩
private def upper (i : Fin (r+1)) : Fin (2*r+2) := ⟨2*i.val+1,by omega⟩
private theorem lu (i : Fin (r+1)) : lower i < upper i := by
  show 2*i.val < 2*i.val+1
  omega
private theorem ul {i j : Fin (r+1)} (lt : i < j) : upper i < lower j := by
  show 2*i.val+1 < 2*j.val
  omega

/-- Only the two upper endpoints are used as matrix indices. -/
theorem move (sup : Supply A P Q H) (even : allEven P) (ok : safe P)
    (rank : sectionBound P Q H N r) (inc : StrictMono x)
    (hits : ∀ i < m, collision A 3 (x i)) (cap : ∀ i < m, x i ≤ row N)
    (f : Fin (2*r+2) → ℕ) (mono : StrictMono f) (small : ∀ i, f i < m) :
    tetrahedron A 3 x m ∨ ∃ i, x (f i) ∈ resSumset A 3 := by
  classical
  by_cases outside : ∃ i, ¬∃ p, label P p ∧ x (f i) = row p
  · obtain ⟨i,hi⟩ := outside
    exact Or.inr ⟨i,(sup.route (hits _ (small i))).resolve_right hi⟩
  push Not at outside
  choose p hp line using outside
  have strict : StrictMono p := by
    intro i j ij
    have u := inc (mono ij)
    rw [line i,line j] at u
    unfold row at u
    omega
  have ip {i j : Fin (2*r+2)} (lt : i < j) : P (p j) := by
    have := strict lt
    exact (hp j).resolve_left (by omega)
  have size (i) : p i ≤ N := by
    have h := cap _ (small i)
    rw [line] at h
    unfold row at h
    omega
  obtain ⟨i,j,ij,clean⟩ := escape rank (fun i => p (upper i))
    (fun i => ip (lu i)) (fun i => size _)
  have a := strict (lu i)
  have b := strict (ul ij)
  have c := strict (lu j)
  have pi := ip (lu i)
  have pj := ip (lu j)
  by_cases top : upperSum Q (p (upper i)+p (upper j))
  · have legal : ¬(p (lower i) + p (upper i) + p (lower j) < p (upper j) ∨
        doubleMix P H (p (lower i)+p (upper i)+p (lower j)+p (upper j))) :=
      fun issue => clean ⟨pi,pj,top,_,_,hp (lower i),hp (lower j),a,b,c,issue⟩
    exact Or.inl (reflect sup even ok (mono (lu i)) (mono (ul ij)) (mono (lu j))
      (small _) (line _) (line _) (line _) (line _) (hp _) pi (ip (ul ij)) pj a b c
      (le_of_not_gt (fun h => legal (Or.inl h))) (fun h => legal (Or.inr h)))
  right
  by_cases answer : Q (p (upper i))
  · refine ⟨upper j,?_⟩
    rw [line]
    exact sup.right pj (fun q => top ⟨_,_,answer,q,(b.trans c).ne,rfl⟩)
  · refine ⟨upper i,?_⟩
    rw [line]
    exact sup.right pi answer

end Erdos338.Four.Lens
