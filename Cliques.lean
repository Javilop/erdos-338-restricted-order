import FixedLaw

/-!
For the ordinary order h, use the graph on totals of distinct words, joining
u,v if u+v belongs to the two-sum support of a finite list of collision totals.
Its K5-free lists have bounded size exactly in the case of equal orders.
A collision total comes from a word with a repetition. No one-row equality,
map of pairs, common root, separation, or incidence restriction is tested.
This file also treats k-uniform cliques on 2k+1 vertices for every k ≥ 2.
-/

set_option autoImplicit false
namespace Erdos338.Clique
open Finset Overlap Overlap.Stencil
open scoped Classical
noncomputable section

variable {A : Set ℕ} {h k m : ℕ} {x y : ℕ → ℕ}

/-- Only rows that actually contain a repeated positive letter can challenge. -/
def collision (A : Set ℕ) (h n : ℕ) : Prop :=
  ∃ R : Multiset ℕ, (∀ a ∈ R, a ∈ A ∧ 0 < a) ∧ R.card ≤ h ∧ ¬ R.Nodup ∧ R.sum = n

/-- Only the support of the k-fold restricted sumset of the m inputs is retained. -/
def support (k m : ℕ) (x : ℕ → ℕ) : Set ℕ :=
  {u | ∃ e ∈ (range m).powersetCard k, (∑ i ∈ e, x i) = u}

/-- The output is any clique. No vertex is asked to match an input value. -/
def clique (A : Set ℕ) (h k : ℕ) (S : Set ℕ) : Prop :=
  ∃ y : ℕ → ℕ, StrictMono y ∧
    (∀ i < 2*k+1, y i ∈ resSumset A h) ∧
    ∀ e ∈ (range (2*k+1)).powersetCard k, (∑ i ∈ e, y i) ∈ S

/-- Only the first m terms of a strictly increasing enumeration are used. -/
def criterion (A : Set ℕ) (h k : ℕ) : Prop :=
  ∃ m : ℕ, ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, collision A h (x i)) → clique A h k (support k m x)

private theorem switched {e : Finset ℕ} {a b n : ℕ}
    (se : e ∈ (range n).powersetCard k) (p : a ∈ e) (q : b ∉ e) (r : b ∈ range n) :
    insert b (e.erase a) ∈ (range n).powersetCard k ∧
    (∑ i ∈ insert b (e.erase a), y i) + y a = (∑ i ∈ e, y i) + y b := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp se
  have nb : b ∉ e.erase a := fun h => q (mem_of_mem_erase h)
  constructor
  · apply mem_powersetCard.mpr
    refine ⟨insert_subset r ((erase_subset _ _).trans sub),?_⟩
    rw [card_insert_of_notMem nb,card_erase_of_mem p]
    have := card_pos.mpr (show e.Nonempty from ⟨a,p⟩)
    omega
  · rw [sum_insert nb]
    have := sum_erase_add e y p
    omega

/-- On strong inputs every choice of edge witnesses is automatically injective.
Swap one vertex each way. A doubled 0-1 incidence vector has no other midpoint. -/
theorem automatic_injection {n : ℕ} (sid : Strong x k) (mon : StrictMono y)
    (φ : Finset ℕ → Finset ℕ)
    (size : ∀ e ∈ (range n).powersetCard k, (φ e).card = k)
    (wt : ∀ e ∈ (range n).powersetCard k, (∑ i ∈ φ e, x i) = ∑ j ∈ e, y j) :
    Set.InjOn φ ((range n).powersetCard k : Set (Finset ℕ)) := by
  intro e he f hf eq
  have se := (mem_powersetCard.mp he)
  have sf := (mem_powersetCard.mp hf)
  by_contra ne
  obtain ⟨a,ae,af⟩ := not_subset.mp (show ¬e ⊆ f from
    fun h => ne (eq_of_subset_of_card_le h (le_of_eq (sf.2.trans se.2.symm))))
  obtain ⟨b,bf,be⟩ := not_subset.mp (show ¬f ⊆ e from
    fun h => ne (eq_of_subset_of_card_le h (le_of_eq (se.2.trans sf.2.symm))).symm)
  obtain ⟨hu,du⟩ := switched (y := y) he ae be (sf.1 bf)
  obtain ⟨hv,dv⟩ := switched (y := y) hf bf af (se.1 ae)
  let u := insert b (e.erase a)
  let v := insert a (f.erase b)
  have four : (φ u).val + (φ v).val = (φ e).val + (φ f).val := by
    refine sid _ _ _ _ (size u hu) (size v hv) (size e he) (size f hf) ?_
    rw [wt u hu,wt v hv,wt e he,wt f hf]
    dsimp [u,v]
    omega
  rw [← eq] at four
  have same : φ u = φ e := by
    apply eq_of_subset_of_card_le _ (le_of_eq ((size _ he).trans (size _ hu).symm))
    intro i p
    have z : i ∈ (φ u).val + (φ v).val := Multiset.mem_add.mpr (.inl p)
    rw [four,Multiset.mem_add] at z
    exact z.elim id id
  have z := wt u hu
  rw [same,wt e he] at z
  dsimp [u] at z
  have ab : y a = y b := by omega
  exact be (mon.injective ab ▸ ae)

theorem forward (hr : HasRestrictedOrder A h) (k : ℕ) : criterion A h k := by
  obtain ⟨N,lift⟩ := Filter.eventually_atTop.mp hr
  refine ⟨N+(2*k+1),?_⟩
  intro x mono _
  let f := fun i : ℕ => N+i
  have fm : StrictMono f := fun _ _ z => Nat.add_lt_add_left z N
  refine ⟨x ∘ f,mono.comp fm,?_,?_⟩
  · intro i _
    exact lift _ ((Nat.le_add_right N i).trans (mono.id_le (f i)))
  intro e mem
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
  refine ⟨e.image f,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨i,p,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.add_lt_add_left (mem_range.mp (sub p)) N)
  · rwa [card_image_of_injective _ fm.injective]
  · exact sum_image fm.injective.injOn

theorem sufficient (ho : HasOrder A h) (hk : 2 ≤ k) (c : criterion A h k) :
    HasRestrictedOrder A h := by
  by_contra fail
  have pos : 0 < k := by omega
  obtain ⟨R,P,_,gap,exc⟩ := bad_flower_gap pos ho fail
  let x := mass R P
  have mono : StrictMono x := by
    intro i j ij
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) pos)).trans_lt (gap i j ij)
  have sid : Strong x k := strong_of_gap pos gap
  have rep (i : ℕ) : collision A h (x i) := by
    have s := exc i
    refine ⟨R+P i,s.allowed,s.size,?_,rfl⟩
    intro nod
    let D : Finset ℕ := ⟨R+P i,nod⟩
    exact s.bad ⟨D,fun a p => (s.allowed a p).1,s.size,(sum_val D).symm⟩
  obtain ⟨m,law⟩ := c
  obtain ⟨y,inc,row,edges⟩ := law x mono (fun i _ => rep i)
  unfold support at edges
  simp only [Set.mem_ofPred_eq] at edges
  choose! φ sub eq using edges
  have size (e) (p : e ∈ (range (2*k+1)).powersetCard k) : (φ e).card = k :=
    (mem_powersetCard.mp (sub e p)).2
  have inj := automatic_injection sid inc φ size eq
  obtain ⟨T,ts,_,detect⟩ := detector pos
  have patch : Patch T k x y φ :=
    ⟨sid,fun e p => size e (ts p),fun e p => eq e (ts p),fun _ p _ q => inj (ts p) (ts q)⟩
  obtain ⟨_,_,u,_,same⟩ := detect patch
  have z : x u ∈ resSumset A h := same.symm ▸ row 0 (by omega)
  exact (exc u).bad z

theorem equivalence (ho : HasOrder A h) (hk : 2 ≤ k) :
    HasRestrictedOrder A h ↔ criterion A h k :=
  ⟨fun hr => forward hr k,sufficient ho hk⟩

def answer (A : Set ℕ) : Prop :=
  ∃ h, HasOrder A h ∧ (∀ t, HasOrder A t → h ≤ t) ∧ criterion A h 2

theorem eq_order : ∀ A : Set ℕ, (∃ h, HasOrder A h) →
    (restrictedOrder A = basisOrder A ↔ answer A) := by
  intro A ho
  rw [fixed_characterization 0 A ho]
  unfold fixedAnswer answer
  apply exists_congr
  intro h
  by_cases hh : HasOrder A h
  · have p := positive_order hh
    rw [← fixed_iff hh (show 2 ≤ h+0+1 by omega),← equivalence hh (le_refl 2)]
  simp [hh]

end
end Erdos338.Clique
