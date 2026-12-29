import PairParam
import PairNoise

/-!
Coloring the available slots by either of two tag pairs does not
change the arithmetic decision. The positive argument constructs
words only in the forward direction. A separate comparison transfers
the negative examples. Alternating colors preserve infinite unlinked
columns for every value of the parameter.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair.Color
noncomputable section

def slots (a : ℕ) (c : ℕ → Bool) (v : ℕ) : Prop :=
  ∃ n, powers n ∧ Param.gate a (n-2) ∧ n=v+(if c n then 4 else 2)

def member (a : ℕ) (c : ℕ → Bool) := basis powers powers Noise.tags (slots a c)

/-- A successful gate gives a word of the chosen color. -/
private theorem supply {a n : ℕ} (c : ℕ → Bool) (pn : powers n)
    (ok : Param.gate a (n-2)) : ∃ t, Word Noise.tags (slots a c) n t := by
  have hi := Noise.powers_spaced.low n pn
  by_cases h : c n = true
  · refine ⟨1,2,n-4,by unfold Noise.tags; decide,by unfold Noise.tags; decide,
      by decide,⟨n,pn,ok,?_⟩,by omega⟩
    rw [ite_eq_left h]
    omega
  · refine ⟨0,1,n-2,by unfold Noise.tags; decide,by unfold Noise.tags; decide,
      by decide,⟨n,pn,ok,?_⟩,by omega⟩
    rw [ite_eq_right h]
    omega

private theorem eitherWord {a : ℕ} (ha : 2 ≤ a) (bad : ¬ ∃ m : ℕ, a = 2^m)
    (c : ℕ → Bool) {x y : ℕ} (px : powers x) (py : powers y) (gap : x < y) :
    (∃ t, Word Noise.tags (slots a c) x t) ∨ (∃ t, Word Noise.tags (slots a c) y t) := by
  have hx := powers_low x px
  have hy := powers_low y py
  by_cases hit : powers (x+a)
  · right
    apply supply c py
    unfold Param.gate
    rw [show y-2+2=y by omega]
    refine ⟨?_, Param.separate bad py⟩
    intro hy'
    have := uniquePair powers_b4 hit py hy' px (by omega)
    omega
  · left
    apply supply c px
    unfold Param.gate
    rw [show x-2+2=x by omega]
    exact ⟨hit,Param.separate bad px⟩

/-- Two disjoint triples of columns suffice. At least one triple has
three words, and two of these agree in parity. -/
theorem positive {a : ℕ} (ha : 2 ≤ a) (bad : ¬ ∃ m : ℕ, a = 2^m)
    (c : ℕ → Bool) : ¬ Run (shadow powers powers Noise.tags (slots a c)) 6 := by
  rintro ⟨w,d,u,hw,hd,cols,grow,links⟩
  obtain ⟨p,eq,px⟩ := align powers_b4 (D := shadow powers powers Noise.tags (slots a c))
    (fun _ h => h.1) (by decide : 4 ≤ 6) hw hd cols grow links
  let z := fun i => u i - p
  let G := fun i => ∃ t, Word Noise.tags (slots a c) (z i) t
  have inc {i j : ℕ} (ij : i < j) (jk : j < 6) : z i < z j := by
    have := (px i (by omega)).1
    have := grow i j ij jk
    unfold z
    omega
  have diff {i j t r : ℕ} (x : Word Noise.tags (slots a c) (z i) t)
      (y : Word Noise.tags (slots a c) (z j) r) (ij : i < j) (jk : j < 6)
      (near : j ≤ i+2) : t%2 ≠ r%2 := by
    intro same
    obtain ⟨s,hs,e⟩ := links i j ij jk near
    obtain ⟨le1,v1⟩ := px i (by omega)
    obtain ⟨le2,v2⟩ := px j jk
    exact hs.2.2 ⟨z i,z j,t,r,v1,v2,(inc ij jk).ne,by unfold z; omega,x,y,same⟩
  have triple (i : ℕ) (hi : i+2 < 6) : ¬ (G i ∧ G (i+1) ∧ G (i+2)) := by
    rintro ⟨⟨t,x⟩,⟨r,y⟩,⟨s,v⟩⟩
    have := diff x y (by omega) (by omega) (by omega)
    have := diff x v (by omega) (by omega) (by omega)
    have := diff y v (by omega) (by omega) (by omega)
    omega
  have early (i : ℕ) (hi : i < 3) : G i := by
    by_contra ng
    have late (j : ℕ) (hj : 3 ≤ j) (jk : j < 6) : G j :=
      (eitherWord ha bad c (px i (by omega)).2 (px j jk).2
        (inc (by omega : i < j) jk)).resolve_left ng
    exact triple 3 (by decide)
      ⟨late 3 (by decide) (by decide),late 4 (by decide) (by decide),
       late 5 (by decide) (by decide)⟩
  exact triple 0 (by decide) ⟨early 0 (by decide),early 1 (by decide),early 2 (by decide)⟩

theorem fiftySeven {a : ℕ} (ha : 2 ≤ a) (bad : ¬ ∃ m : ℕ, a = 2^m)
    (c : ℕ → Bool) {x : ℕ → ℕ} (inc : StrictMono x) :
    tetrahedron (member a c) 3 x 57 :=
  force powers_b4 (by decide : 0 < 6) (positive ha bad c) inc

/- The converse comparison is used only from this point onwards. -/
private theorem oldWord {a n t : ℕ} {c : ℕ → Bool} (pn : powers n)
    (wx : Word Noise.tags (slots a c) n t) : Word twoTags (Param.gate a) n 0 := by
  obtain ⟨u,v,ht,hu,tu,⟨m,pm,ok,slot⟩,eq⟩ := wx
  unfold Noise.tags at ht hu
  have same := Noise.powers_spaced.apart m n pm pn
    (by split at slot <;> omega) (by split at slot <;> omega)
  subst m
  have := powers_low n pn
  exact ⟨1,n-2,by unfold twoTags; decide,by unfold twoTags; decide,by decide,ok,by omega⟩

theorem oldShadow {a s : ℕ} (c : ℕ → Bool)
    (hs : shadow powers powers twoTags (Param.gate a) s) :
    shadow powers powers Noise.tags (slots a c) s := by
  refine ⟨hs.1,hs.2.1,?_⟩
  rintro ⟨x,y,t,r,px,py,ne,eq,wx,wy,_⟩
  exact hs.2.2 ⟨x,y,0,0,px,py,ne,eq,oldWord px wx,oldWord py wy,rfl⟩

theorem negative {m : ℕ} (hm : 0 < m) (c : ℕ → Bool) (k : ℕ) :
    Run (shadow powers powers Noise.tags (slots (2^m) c)) k := by
  obtain ⟨w,d,u,hw,hd,cols,grow,links⟩ := Param.negative hm k
  refine ⟨w,d,u,oldShadow c hw,hd,?_,grow,?_⟩
  · intro i hi
    exact ⟨oldShadow c (cols i hi).1,oldShadow c (cols i hi).2⟩
  · intro i j ij jk near
    obtain ⟨s,hs,e⟩ := links i j ij jk near
    exact ⟨s,oldShadow c hs,e⟩

theorem decision {a : ℕ} (ha : 2 ≤ a) (c : ℕ → Bool) :
    fromSet (member a c) ↔ ¬ ∃ m : ℕ, a = 2^m := by
  have p0 : ¬ powers 0 := fun p => (by have := powers_low 0 p; omega)
  obtain ⟨p,q,e,w⟩ := readBack (E:=Noise.tags) (W:=slots a c) p0 p0
  unfold fromSet member
  rw [p,q,e,w]
  constructor
  · rintro ⟨k,_,stop⟩ ⟨m,rfl⟩
    have hm : 0 < m := by
      by_contra zero
      rw [show m=0 by omega] at ha
      omega
    exact stop (negative hm c k)
  · exact fun bad => ⟨6,by decide,positive ha bad c⟩

theorem orders {a : ℕ} (ha : 2 ≤ a) (c : ℕ → Bool) :
    basisOrder (member a c) = 3 ∧
    (restrictedOrder (member a c) = 3 ↔ ¬ ∃ m : ℕ, a = 2^m) ∧
    (restrictedOrder (member a c) = 4 ↔ ∃ m : ℕ, a = 2^m) := by
  have p0 : ¬ powers 0 := fun p => (by have := powers_low 0 p; omega)
  obtain ⟨h,yes,no⟩ := exactOrders (E:=Noise.tags) (W:=slots a c)
    powers_b4 powers_b4 p0 p0
  exact ⟨h,yes.trans (decision ha c),no.trans ((not_congr (decision ha c)).trans not_not)⟩

private theorem noiseWord {a x t : ℕ} {c : ℕ → Bool}
    (wx : Word Noise.tags (slots a c) x t) :
    Word Noise.tags (Noise.slots powers c) x t := by
  obtain ⟨u,v,ht,hu,tu,⟨n,hn,_,e⟩,eq⟩ := wx
  exact ⟨u,v,ht,hu,tu,⟨n,hn,e⟩,eq⟩

theorem noiseShadow (a : ℕ) {c : ℕ → Bool} {s : ℕ}
    (hs : shadow powers powers Noise.tags (Noise.slots powers c) s) :
    shadow powers powers Noise.tags (slots a c) s := by
  refine ⟨hs.1,hs.2.1,?_⟩
  rintro ⟨x,y,t,r,px,py,ne,eq,wx,wy,par⟩
  exact hs.2.2 ⟨x,y,t,r,px,py,ne,eq,noiseWord wx,noiseWord wy,par⟩

/-- With alternating colors, a fixed difference still gives an infinite
sequence of separated columns on both sides of the decision. -/
theorem unlinked (a : ℕ) :
    ∃ u : ℕ → ℕ,
      (∀ i, shadow powers powers Noise.tags (slots a Noise.phase) (u i) ∧
        shadow powers powers Noise.tags (slots a Noise.phase) (u i+32736)) ∧
      ∀ i j, i < j → 2 * u i < u j := by
  obtain ⟨u,p,grow⟩ := Noise.unlinked
  exact ⟨u,fun i => ⟨noiseShadow a (p i).1,noiseShadow a (p i).2⟩,grow⟩

end
end Erdos338.Four.Pair.Color
