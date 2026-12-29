import Four
import Mathlib.Data.Finset.Sort

/-!
A quantitative graph bound from counts on shells.  No enumeration of the
exceptional totals.  In fact the labels need not be collision totals.
-/
set_option autoImplicit false
namespace Erdos338.Four.Shell
open Finset
open scoped Classical
noncomputable section

variable {A : Set ℕ} {h m N M k : ℕ} {x : ℕ → ℕ} {P : ℕ → Prop}

/-- Only counts on intervals with outer radius eight times the inner radius. -/
def Sparse (P : ℕ → Prop) (M k : ℕ) : Prop :=
  ∀ y : ℕ, M < y → ∀ u : Finset ℕ,
    (∀ n ∈ u, P n ∧ n ≤ y ∧ y - M ≤ 8*(n-M)) → u.card ≤ k

/-- A seed may fail only on marked blocks. The marked set need not equal
the exceptions, and the band location is absent from the conclusion. -/
structure Band (A : Set ℕ) (h N M k : ℕ) (P : ℕ → Prop) : Prop where
  start : 2*N ≤ M
  within : ∀ n, N ≤ n → P n → M ≤ n ∧ n ≤ 2*M
  seed : ∀ n, N ≤ n → ¬P n → n ∈ resSumset A h
  sparse : Sparse P M k

def budget (N k : ℕ) := N + 8*k + 8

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

private def flip (a b c d : ℕ) := (b+c+d-a)/2

/-- Reverse the order of the four reflected vertices.  Each of the six
edges uses the complementary pair of labels. -/
private theorem reflect (inc : StrictMono x) {i j l z : ℕ}
    (ij : i < j) (jl : j < l) (lz : l < z) (zm : z < m)
    (pa : x i % 2 = x z % 2) (pb : x j % 2 = x z % 2) (pc : x l % 2 = x z % 2)
    (positive : x z ≤ x i + x j + x l)
    (a : flip (x i) (x j) (x l) (x z) ∈ resSumset A h)
    (b : flip (x j) (x i) (x l) (x z) ∈ resSumset A h)
    (c : flip (x l) (x i) (x j) (x z) ∈ resSumset A h)
    (d : flip (x z) (x i) (x j) (x l) ∈ resSumset A h) :
    tetrahedron A h x m := by
  have ab := inc ij
  have bc := inc jl
  have cd := inc lz
  refine ⟨_,_,_,_,?_,?_,?_,d,c,b,a,
    ⟨i,j,ij,by omega,?_⟩,⟨i,l,ij.trans jl,by omega,?_⟩,⟨i,z,by omega,zm,?_⟩,
    ⟨j,l,jl,by omega,?_⟩,⟨j,z,jl.trans lz,zm,?_⟩,⟨l,z,lz,zm,?_⟩⟩
  all_goals unfold flip; omega

private theorem atMost {T : Finset ℕ} {y : ℕ} (sp : Sparse P M k) (my : M < y)
    (f : ℕ → ℕ) (inj : Set.InjOn f ↑T)
    (shell : ∀ i ∈ T, f i ≤ y ∧ y - M ≤ 8*(f i - M)) :
    (T.filter fun i => P (f i)).card ≤ k := by
  let F := T.filter fun i => P (f i)
  have sub : F ⊆ T := filter_subset _ _
  have ge : (F.image f).card ≤ k := by
    apply sp y my
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact ⟨(mem_filter.mp hi).2,shell i (sub hi)⟩
  rwa [card_image_of_injOn (inj.mono (show (↑F : Set ℕ) ⊆ ↑T from sub))] at ge

private theorem avoidThree {T : Finset ℕ} {f g l : ℕ → ℕ}
    (a : (T.filter fun i => P (f i)).card ≤ k)
    (b : (T.filter fun i => P (g i)).card ≤ k)
    (c : (T.filter fun i => P (l i)).card ≤ k) (sz : 3*k < T.card) :
    ∃ i ∈ T, ¬ P (f i) ∧ ¬ P (g i) ∧ ¬ P (l i) := by
  by_contra! h
  let F := T.filter fun i => P (f i)
  let G := T.filter fun i => P (g i)
  let L := T.filter fun i => P (l i)
  have incl : T ⊆ F ∪ G ∪ L := by
    intro i hi
    by_cases u : P (f i)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,u⟩))
    by_cases v : P (g i)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,v⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h i hi u v⟩)
  have t := card_le_card incl
  have p := card_union_le (F ∪ G) L
  have q := card_union_le F G
  change F.card ≤ k at a
  change G.card ≤ k at b
  change L.card ≤ k at c
  omega


private theorem window {a b c y : ℕ} (a₀ : M ≤ a) (b₀ : M ≤ b) (c₀ : M ≤ c)
    (a₁ : 8*(a-M) ≤ y-M) (b₁ : 8*(b-M) ≤ y-M) (c₁ : 8*(c-M) ≤ y-M)
    (my : M < y) (pa : a%2 = y%2) (pb : b%2 = y%2) (pc : c%2 = y%2) :
    flip a b c y ≤ y ∧ y - M ≤ 8*(flip a b c y - M) := by
  unfold flip
  omega

private theorem fromSmall (bd : Band A h N M k P) (inc : StrictMono x)
    {z : ℕ} (zm : z < m) (my : M < x z) (ym : x z ≤ 2*M) {S : Finset ℕ}
    (sm : ∀ i ∈ S, M ≤ x i ∧ 8*(x i - M) ≤ x z - M ∧ x i%2 = x z%2)
    (sz : 3*k+3 ≤ S.card) : tetrahedron A h x m := by
  let i := S.min' (by exact card_pos.mp (by omega))
  have hi : i ∈ S := S.min'_mem _
  let V := S.erase i
  have vsize : V.card = S.card - 1 := card_erase_of_mem hi
  let j := V.min' (by exact card_pos.mp (by omega))
  have hj : j ∈ V := V.min'_mem _
  have jS := (mem_erase.mp hj).2
  have ij : i < j := lt_of_le_of_ne (S.min'_le j jS) (mem_erase.mp hj).1.symm
  let T := V.erase j
  have tsize : T.card = V.card - 1 := card_erase_of_mem hj
  have tj (l : ℕ) (hl : l ∈ T) : j < l :=
    lt_of_le_of_ne (V.min'_le l (mem_erase.mp hl).2) (mem_erase.mp hl).1.symm
  have tS (l : ℕ) (hl : l ∈ T) : l ∈ S := (mem_erase.mp (mem_erase.mp hl).2).2
  obtain ⟨ai,bi,pi⟩ := sm i hi
  obtain ⟨aj,bj,pj⟩ := sm j jS
  have ts (l : ℕ) (hl : l ∈ T) := sm l (tS l hl)
  let f := fun l => flip (x i) (x j) (x l) (x z)
  let g := fun l => flip (x j) (x i) (x l) (x z)
  let r := fun l => flip (x l) (x i) (x j) (x z)
  have f₁ : Set.InjOn f ↑T := by
    intro l hl w hw he
    obtain ⟨al,bl,pl⟩ := ts l hl
    obtain ⟨aw,bw,pw⟩ := ts w hw
    apply inc.injective
    dsimp [f,flip] at he
    omega
  have g₁ : Set.InjOn g ↑T := by
    intro l hl w hw he
    obtain ⟨al,bl,pl⟩ := ts l hl
    obtain ⟨aw,bw,pw⟩ := ts w hw
    apply inc.injective
    dsimp [g,flip] at he
    omega
  have r₁ : Set.InjOn r ↑T := by
    intro l hl w hw he
    obtain ⟨al,bl,pl⟩ := ts l hl
    obtain ⟨aw,bw,pw⟩ := ts w hw
    apply inc.injective
    dsimp [r,flip] at he
    omega
  have f₂ (l : ℕ) (hl : l ∈ T) :=
    window ai aj (ts l hl).1 bi bj (ts l hl).2.1 my pi pj (ts l hl).2.2
  have g₂ (l : ℕ) (hl : l ∈ T) :=
    window aj ai (ts l hl).1 bj bi (ts l hl).2.1 my pj pi (ts l hl).2.2
  have r₂ (l : ℕ) (hl : l ∈ T) :=
    window (ts l hl).1 ai aj (ts l hl).2.1 bi bj my (ts l hl).2.2 pi pj
  obtain ⟨l,hl,p,q,s⟩ := avoidThree
    (atMost bd.sparse my f f₁ f₂) (atMost bd.sparse my g g₁ g₂)
    (atMost bd.sparse my r r₁ r₂) (by omega)
  obtain ⟨al,bl,pl⟩ := ts l hl
  have mn := bd.start
  have lz : l < z := inc.lt_iff_lt.mp (by omega)
  have low : N ≤ flip (x z) (x i) (x j) (x l) := by unfold flip; omega
  have upper : flip (x z) (x i) (x j) (x l) < M := by unfold flip; omega
  refine reflect inc ij (tj l hl) lz zm pi pj pl (by omega)
    (bd.seed _ ?_ p) (bd.seed _ ?_ q) (bd.seed _ ?_ s) (bd.seed _ low ?_)
  · have := (f₂ l hl).2
    omega
  · have := (g₂ l hl).2
    omega
  · have := (r₂ l hl).2
    omega
  · exact fun hz => (not_le.mpr upper) (bd.within _ low hz).1


private theorem fromParity (bd : Band A h N M k P) (inc : StrictMono x)
    {U : Finset ℕ} (u : ∀ i ∈ U, i < m ∧ N ≤ x i ∧ P (x i))
    (par : ∀ i ∈ U, ∀ j ∈ U, x i%2 = x j%2) (sz : 4*k+3 ≤ U.card) :
    tetrahedron A h x m := by
  let z := U.max' (card_pos.mp (by omega))
  have hz : z ∈ U := U.max'_mem _
  obtain ⟨zm,nz,pz⟩ := u z hz
  obtain ⟨_,ym⟩ := bd.within _ nz pz
  have within (i : ℕ) (hi : i ∈ U) := (bd.within _ (u i hi).2.1 (u i hi).2.2).1
  have top (i : ℕ) (hi : i ∈ U) : x i ≤ x z := inc.monotone (U.le_max' i hi)
  have my : M < x z := by
    by_contra! h
    have le : U.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have := within i hi
      have := within j hj
      have := top i hi
      have := top j hj
      apply inc.injective
      omega
    omega
  let Q : ℕ → Prop := fun i => 8*(x i - M) ≤ x z - M
  let L := U.filter fun i => ¬Q i
  have large : L.card ≤ k := by
    rw [← card_image_of_injective L inc.injective]
    apply bd.sparse _ my
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨im,gt⟩ := mem_filter.mp hi
    exact ⟨(u i im).2.2,top i im, (not_le.mp gt).le⟩
  have split := card_filter_add_card_filter_not (s:=U) Q
  apply fromSmall bd inc zm my ym (S := U.filter Q)
  · intro i hi
    obtain ⟨im,t⟩ := mem_filter.mp hi
    exact ⟨within i im,t,par i im z hz⟩
  · dsimp [L] at large
    omega


/-- This conclusion bounds the graph itself, for arbitrary labels.
It never uses eventual restricted representability. -/
theorem Band.clique (bd : Band A h N M k P) (inc : StrictMono x) :
    tetrahedron A h x (budget N k) := by
  let U := Ico N (budget N k)
  have sz : U.card = 8*k+8 := by simp [U, Nat.card_Ico,budget]; omega
  let Q := fun i => ¬P (x i)
  by_cases many : 4 ≤ (U.filter Q).card
  · refine direct inc ?_ many
    intro i hi
    obtain ⟨im,t⟩ := mem_filter.mp hi
    obtain ⟨ni,ip⟩ := mem_Ico.mp im
    exact ⟨ip,bd.seed _ (ni.trans (inc.id_le i)) t⟩
  let V := U.filter fun i => ¬Q i
  have vs : 8*k+5 ≤ V.card := by
    have := card_filter_add_card_filter_not (s:=U) Q
    dsimp [V]
    omega
  have v (i : ℕ) (hi : i ∈ V) : i < budget N k ∧ N ≤ x i ∧ P (x i) := by
    obtain ⟨im,t⟩ := mem_filter.mp hi
    obtain ⟨ni,ip⟩ := mem_Ico.mp im
    exact ⟨ip, ni.trans (inc.id_le i),not_not.mp t⟩
  let R := fun i => x i % 2 = 0
  have count := card_filter_add_card_filter_not (s:=V) R
  by_cases even : 4*k+3 ≤ (V.filter R).card
  · refine fromParity bd inc (fun i hi => v i (mem_filter.mp hi).1) ?_ even
    intro i hi j hj
    exact (show x i%2 = 0 from (mem_filter.mp hi).2).trans
      (show x j%2 = 0 from (mem_filter.mp hj).2).symm
  have odd : 4*k+3 ≤ (V.filter fun i => ¬R i).card := by omega
  refine fromParity bd inc (fun i hi => v i (mem_filter.mp hi).1) ?_ odd
  intro i hi j hj
  have si : x i % 2 ≠ 0 := (mem_filter.mp hi).2
  have sj : x j % 2 ≠ 0 := (mem_filter.mp hj).2
  omega

theorem Band.passes (bd : Band A h N M k P) : test A h :=
  ⟨budget N k,fun _ inc _ => bd.clique inc⟩


end
end Erdos338.Four.Shell
