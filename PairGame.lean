import PairData

/-!
The pool consists of unused indices. A comparison outside D returns
one certified vertex. If all comparisons lie in D, we obtain a run,
a reflected clique, or a certified vertex from an auxiliary comparison.
Only the returned index is erased. The only filters are by parity.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Game
open Finset
open scoped Classical
noncomputable section

variable {A : Set ℕ} {h m N k : ℕ} {x : ℕ → ℕ} {D : ℕ → Prop} {I : Finset ℕ}

/-- An offset and an index for it in the current challenge. -/
private def Present (N : ℕ) (x : ℕ → ℕ) (I : Finset ℕ) (a : ℕ) : Prop :=
  ∃ i ∈ I, x i = N + a

private def Red (D : ℕ → Prop) (N : ℕ) (x : ℕ → ℕ) (I : Finset ℕ) : Prop :=
  ∀ a b, Present N x I a → Present N x I b → a < b → D (a+b)

private def Advance (A : Set ℕ) (h : ℕ) (x : ℕ → ℕ) (m : ℕ) (I : Finset ℕ) : Prop :=
  tetrahedron A h x m ∨ ∃ i ∈ I, x i ∈ resSumset A h

private theorem give {a : ℕ} (p : Present N x I a) (va : N+a ∈ resSumset A h) :
    ∃ i ∈ I, x i ∈ resSumset A h := by
  obtain ⟨i,hi,e⟩ := p
  exact ⟨i,hi,e.symm ▸ va⟩

private theorem partner (cert : Cert A h N D) {a z : ℕ}
    (p : Present N x I a) (hz : ¬ D z) (le : a ≤ z) (ne : 2*a ≠ z) :
    N + (z-a) ∈ resSumset A h ∨ ∃ i ∈ I, x i ∈ resSumset A h := by
  have off : ¬ D (a + (z-a)) := by rwa [show a + (z-a) = z by omega]
  rcases cert a (z-a) (by omega) off with first | second
  · exact Or.inr (give p first)
  · exact Or.inl second

private theorem pairEdge (bound : ∀ i ∈ I, i < m) {a b u v : ℕ}
    (p : Present N x I a) (q : Present N x I b)
    (ab : a < b) (e : N + a + (N + b) = u + v) : edge x m u v := by
  obtain ⟨i,im,hi⟩ := p
  obtain ⟨j,jm,hj⟩ := q
  rcases lt_trichotomy i j with ij|rfl|ji
  · exact ⟨i,j,ij,bound j jm,by omega⟩
  · omega
  · exact ⟨j,i,ji,bound i im,by omega⟩

private def offCentre (a b c d : ℕ) : Prop :=
  a+b+c+d ≠ 4*b ∧ a+b+c+d ≠ 4*c

/-- Probe a common sum z. Each probe either returns an input or provides
the complementary vertex needed by the reflection. -/
private theorem quartet (cert : Cert A h N D) (ap : NoAP D)
    (bound : ∀ i ∈ I, i < m) (red : Red D N x I) {a b c d : ℕ}
    (pa : Present N x I a) (pb : Present N x I b)
    (pc : Present N x I c) (pd : Present N x I d)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (pe : (a+b+c+d)%2=0) (pos : d ≤ a+b+c) (out : offCentre a b c d) :
    Advance A h x m I := by
  let z := (a+b+c+d)/2
  have zsum : 2*z = a+b+c+d := by unfold z; omega
  have hz : ¬D z := by
    intro he
    have := ap _ _ _ (red a b pa pb ab) he (red c d pc pd cd) (by omega)
    omega
  unfold offCentre at out
  rcases partner cert pa hz (by omega) (by omega) with va | got
  case inr => exact Or.inr got
  rcases partner cert pb hz (by omega) (by omega) with vb | got
  case inr => exact Or.inr got
  rcases partner cert pc hz (by omega) (by omega) with vc | got
  case inr => exact Or.inr got
  rcases partner cert pd hz (by omega) (by omega) with vd | got
  case inr => exact Or.inr got
  exact Or.inl ⟨_,_,_,_,by omega,by omega,by omega,vd,vc,vb,va,
    pairEdge bound pa pb ab (by omega), pairEdge bound pa pc (by omega) (by omega),
    pairEdge bound pa pd (by omega) (by omega), pairEdge bound pb pc bc (by omega),
    pairEdge bound pb pd (by omega) (by omega), pairEdge bound pc pd cd (by omega)⟩

private theorem five (cert : Cert A h N D) (ap : NoAP D)
    (bound : ∀ i ∈ I, i < m) (red : Red D N x I) {U : Finset ℕ}
    (p : ∀ a ∈ U, Present N x I a) (close : ∀ a ∈ U, ∀ b ∈ U, b ≤ 3*a)
    (par : ∀ a ∈ U, ∀ b ∈ U, a%2=b%2) (sz : 5 ≤ U.card) :
    Advance A h x m I := by
  obtain ⟨t,sub,eq⟩ := exists_subset_card_eq sz
  let f := t.orderEmbOfFin eq
  have fm (i : Fin 5) : f i ∈ U := sub (t.orderEmbOfFin_mem eq i)
  have pf (i : Fin 5) := p (f i) (fm i)
  have ab : f 0 < f 1 := f.strictMono (by decide)
  have bc : f 1 < f 2 := f.strictMono (by decide)
  have cd : f 2 < f 3 := f.strictMono (by decide)
  have de : f 3 < f 4 := f.strictMono (by decide)
  have bd := close _ (fm 0) _ (fm 4)
  have p1 := par _ (fm 0) _ (fm 1)
  have p2 := par _ (fm 0) _ (fm 2)
  have p3 := par _ (fm 0) _ (fm 3)
  have p4 := par _ (fm 0) _ (fm 4)
  have choose : offCentre (f 0) (f 1) (f 2) (f 3) ∨
      offCentre (f 0) (f 1) (f 2) (f 4) ∨
      offCentre (f 0) (f 2) (f 3) (f 4) ∨
      offCentre (f 1) (f 2) (f 3) (f 4) := by
    unfold offCentre
    omega
  rcases choose with h1 | h2 | h3 | h4
  · exact quartet cert ap bound red (pf 0) (pf 1) (pf 2) (pf 3) ab bc cd
      (by omega) (by omega) h1
  · exact quartet cert ap bound red (pf 0) (pf 1) (pf 2) (pf 4) ab bc (by omega)
      (by omega) (by omega) h2
  · exact quartet cert ap bound red (pf 0) (pf 2) (pf 3) (pf 4) (by omega) cd de
      (by omega) (by omega) h3
  · exact quartet cert ap bound red (pf 1) (pf 2) (pf 3) (pf 4) bc cd de
      (by omega) (by omega) h4

private theorem near (cert : Cert A h N D) (ap : NoAP D)
    (bound : ∀ i ∈ I, i < m) (red : Red D N x I) {U : Finset ℕ}
    (p : ∀ a ∈ U, Present N x I a) (close : ∀ a ∈ U, ∀ b ∈ U, b ≤ 3*a)
    (sz : 9 ≤ U.card) : Advance A h x m I := by
  let R := fun i : ℕ => i%2 = 0
  have count := card_filter_add_card_filter_not (s:=U) R
  by_cases even : 5 ≤ (U.filter R).card
  · apply five cert ap bound red (fun i hi => p i (mem_filter.mp hi).1)
      (fun i hi j hj => close i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) _ even
    intro i hi j hj
    exact (show i%2=0 from (mem_filter.mp hi).2).trans
      (show j%2=0 from (mem_filter.mp hj).2).symm
  have odd : 5 ≤ (U.filter fun i => ¬R i).card := by omega
  apply five cert ap bound red (fun i hi => p i (mem_filter.mp hi).1)
    (fun i hi j hj => close i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) _ odd
  intro i hi j hj
  have si : i%2 ≠ 0 := (mem_filter.mp hi).2
  have sj : j%2 ≠ 0 := (mem_filter.mp hj).2
  omega

/-- Compare every eighth offset. A slow pair provides nine inputs for
the parity argument. Otherwise the offsets give the required run. -/
private theorem runOrAdvance (cert : Cert A h N D) (ap : NoAP D)
    (bound : ∀ i ∈ I, i < m) (red : Red D N x I) (f : ℕ → ℕ)
    (mono : ∀ i j, i < j → j < 8*k+3 → f i < f j)
    (mem : ∀ i < 8*k+3, Present N x I (f i)) :
    Run D k ∨ Advance A h x m I := by
  let r := fun i : ℕ => 2+8*i
  let u := fun i => f 0 + f (r i)
  have f01 := mono 0 1 (by decide) (by omega)
  have kr (i : ℕ) (hi : i < k) : r i < 8*k+3 := by unfold r; omega
  have above (i : ℕ) (hi : i < k) := mono 1 (r i) (by unfold r; omega) (kr i hi)
  have row (i : ℕ) (hi : i < k) := mem (r i) (kr i hi)
  by_cases slow : ∃ i < k, ∃ j < k, i < j ∧ u j ≤ 2*u i
  · obtain ⟨i,ik,j,jk,ij,small⟩ := slow
    let B := Icc (r i) (r j)
    have window (a : ℕ) (ha : a ∈ B) :
        f (r i) ≤ f a ∧ f a ≤ f (r j) ∧ a < 8*k + 3 := by
      obtain ⟨ia,aj⟩ := mem_Icc.mp ha
      have jr := kr j jk
      constructor
      · rcases ia.eq_or_lt with e|lt
        · rw [e]
        · exact (mono _ _ lt (by omega)).le
      constructor
      · rcases aj.eq_or_lt with e|lt
        · rw [e]
        · exact (mono _ _ lt jr).le
      · omega
    have pool : ∀ a ∈ B.image f, Present N x I a := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact mem b (window b hb).2.2
    have close : ∀ a ∈ B.image f, ∀ b ∈ B.image f, b ≤ 3*a := by
      intro a ha b hb
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      have := above i ik
      have := (window v hv).1
      have := (window w hw).2.1
      dsimp [u] at small
      omega
    have inj : Set.InjOn f ↑B := by
      intro a ha b hb e
      rcases lt_trichotomy a b with lt|eq|gt
      · exact False.elim ((mono _ _ lt (window b hb).2.2).ne e)
      · exact eq
      · exact False.elim ((mono _ _ gt (window a ha).2.2).ne e.symm)
    refine Or.inr (near cert ap bound red pool close ?_)
    rw [card_image_of_injOn inj]
    dsimp [B,r]
    rw [Nat.card_Icc]
    omega
  left
  refine ⟨f 0 + f 1, f 1 - f 0, u, red _ _ (mem 0 (by omega)) (mem 1 (by omega)) f01,
    by omega, ?_, ?_, ?_⟩
  · intro i hi
    have rb := red _ _ (mem 1 (by omega)) (row i hi) (above i hi)
    have e : u i + (f 1 - f 0) = f 1 + f (r i) := by dsimp [u]; omega
    exact ⟨red _ _ (mem 0 (by omega)) (row i hi) (f01.trans (above i hi)), e.symm ▸ rb⟩
  · intro i j ij jk
    exact lt_of_not_ge (fun bad => slow ⟨i,ij.trans jk,j,jk,ij,bad⟩)
  · intro i j ij jk _
    have lt := mono (r i) (r j) (by unfold r; omega) (kr j jk)
    exact ⟨_,red _ _ (row i (by omega)) (row j jk) lt,by dsimp [u]; omega⟩

/-- A single move on unused indices. Check pair sums in D. An off-set
comparison gives an endpoint, and an all-red pool uses the run argument. -/
theorem step (cert : Cert A h N D) (ap : NoAP D) (inc : StrictMono x)
    {I : Finset ℕ} (eligible : ∀ i ∈ I, N ≤ x i ∧ i < m) (sz : 8*k+3 ≤ I.card) :
    Run D k ∨ tetrahedron A h x m ∨ ∃ i ∈ I, x i ∈ resSumset A h := by
  by_cases green : ∃ i ∈ I, ∃ j ∈ I, i < j ∧ ¬D ((x i-N)+(x j-N))
  · obtain ⟨i,hi,j,hj,ij,off⟩ := green
    have low := (eligible i hi).1
    have lt := inc ij
    rcases cert (x i-N) (x j-N) (by omega) off with first | second
    · rw [show N+(x i-N) = x i by omega] at first
      exact Or.inr (Or.inr ⟨i,hi,first⟩)
    · rw [show N+(x j-N) = x j by omega] at second
      exact Or.inr (Or.inr ⟨j,hj,second⟩)
  have red : Red D N x I := by
    rintro a b ⟨i,hi,xi⟩ ⟨j,hj,xj⟩ ab
    have ij := inc.lt_iff_lt.mp (show x i < x j by omega)
    by_contra off
    exact green ⟨i,hi,j,hj,ij,by rwa [show x i-N = a by omega, show x j-N = b by omega]⟩
  obtain ⟨t,sub,eq⟩ := exists_subset_card_eq sz
  let e := t.orderEmbOfFin eq
  let f := fun i => if a : i < 8*k+3 then x (e ⟨i,a⟩) - N else 0
  have ok (i : Fin (8*k+3)) : e i ∈ I := sub (t.orderEmbOfFin_mem eq i)
  have low (i : Fin (8*k+3)) := (eligible (e i) (ok i)).1
  apply runOrAdvance cert ap (fun i hi => (eligible i hi).2) red f
  · intro i j ij jk
    have ik : i < 8*k+3 := by omega
    have lt : e ⟨i,ik⟩ < e ⟨j,jk⟩ := e.strictMono ij
    have := inc lt
    have := low ⟨i,ik⟩
    simp only [f,dite_eq_left ik,dite_eq_left jk]
    omega
  · intro i ik
    refine ⟨e ⟨i,ik⟩,ok _,?_⟩
    have := low ⟨i,ik⟩
    simp only [f,dite_eq_left ik]
    omega

/-- Collect r certified indices. Each successful comparison removes just
one index, and the next step can still use its partner. -/
private theorem collect (cert : Cert A h N D) (ap : NoAP D) (stop : ¬Run D k)
    (inc : StrictMono x) (r : ℕ) (eligible : ∀ i ∈ I, N ≤ x i ∧ i < m)
    (sz : 8*k+2+r ≤ I.card) :
    tetrahedron A h x m ∨ ∃ U : Finset ℕ, U ⊆ I ∧ U.card = r ∧
      ∀ i ∈ U, x i ∈ resSumset A h := by
  induction r generalizing I with
  | zero => exact Or.inr ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ r ih =>
    rcases step (k:=k) cert ap inc eligible (by omega) with run | hit | ⟨i,hi,vi⟩
    · exact (stop run).elim
    · exact Or.inl hit
    have next (j : ℕ) (hj : j ∈ I.erase i) := eligible j (mem_erase.mp hj).2
    have left := card_erase_of_mem hi
    rcases ih next (by omega) with hit | ⟨U,sub,eq,good⟩
    · exact Or.inl hit
    have fresh : i ∉ U := fun hmem => (mem_erase.mp (sub hmem)).1 rfl
    refine Or.inr ⟨insert i U,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | belongs
      · exact hi
      · exact (mem_erase.mp (sub belongs)).2
    · rw [card_insert_of_notMem fresh,eq]
    · intro j hj
      rcases mem_insert.mp hj with rfl | belongs
      · exact vi
      · exact good j belongs

private theorem direct (inc : StrictMono x) {U : Finset ℕ}
    (hu : ∀ i ∈ U, i < m ∧ x i ∈ resSumset A h) (sz : 4 ≤ U.card) :
    tetrahedron A h x m := by
  obtain ⟨t,sub,eq⟩ := exists_subset_card_eq sz
  let f := t.orderEmbOfFin eq
  have p (i : Fin 4) := hu _ (sub (t.orderEmbOfFin_mem eq i))
  have a : f 0 < f 1 := f.strictMono (by decide)
  have b : f 1 < f 2 := f.strictMono (by decide)
  have c : f 2 < f 3 := f.strictMono (by decide)
  exact ⟨x (f 0), x (f 1), x (f 2), x (f 3), inc a, inc b, inc c,
    (p 0).2, (p 1).2, (p 2).2, (p 3).2,
    ⟨_,_,a,(p 1).1,rfl⟩, ⟨_,_,a.trans b,(p 2).1,rfl⟩, ⟨_,_,b,(p 2).1,rfl⟩,
    ⟨_,_,a.trans (b.trans c),(p 3).1,rfl⟩, ⟨_,_,b.trans c,(p 3).1,rfl⟩,
    ⟨_,_,c,(p 3).1,rfl⟩⟩

/-- Four moves suffice. No membership filter on the restricted sumset
enters the construction. -/
theorem clique (cert : Cert A h N D) (ap : NoAP D) (stop : ¬Run D k)
    (inc : StrictMono x) : tetrahedron A h x (N + 8*k + 6) := by
  let m := N + 8*k + 6
  let U := Ico N m
  have sz : U.card = 8*k+6 := by simp [U, Nat.card_Ico,m]; omega
  have eligible (i : ℕ) (hi : i ∈ U) : N ≤ x i ∧ i < m := by
    obtain ⟨ni,im⟩ := mem_Ico.mp hi
    exact ⟨ni.trans (inc.id_le i),im⟩
  rcases collect cert ap stop inc 4 eligible (by omega) with hit | ⟨F,sub,eq,good⟩
  · exact hit
  exact direct inc (U:=F) (fun i hi => ⟨(eligible i (sub hi)).2, good i hi⟩) eq.ge

theorem passes (cert : Cert A h N D) (ap : NoAP D) (stop : ¬Run D k) : test A h :=
  ⟨_,fun _ inc _ => clique cert ap stop inc⟩

end
end Erdos338.Four.Pair.Game
