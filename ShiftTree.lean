import ShiftDecision

/-!
A deterministic depth bound with the first column and all second-column
pair sums supplied. Each internal node tests just one membership bit of
the basis. A leaf must give the same four numerical vertices for every
completion consistent with its path.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

open Finset
variable {N m d t r : ℕ} {x : ℕ → ℕ} {Q : ℕ → Prop}

/-- At a leaf the edge witnesses and the four vertices are fixed. -/
def fixedClique (N : ℕ) (x : ℕ → ℕ) (m : ℕ) (W : (ℕ → Prop) → Prop) : Prop :=
  ∃ a b c e, a < b ∧ b < c ∧ c < e ∧
    edge x m a b ∧ edge x m a c ∧ edge x m b c ∧
    edge x m a e ∧ edge x m b e ∧ edge x m c e ∧
    ∀ R, W R → a ∈ resSumset (family N R) 3 ∧ b ∈ resSumset (family N R) 3 ∧
      c ∈ resSumset (family N R) 3 ∧ e ∈ resSumset (family N R) 3

/-- An adaptive membership decision tree of depth at most the specified
natural number, with a set of possible second columns at the root. -/
inductive Tree (N : ℕ) (x : ℕ → ℕ) (m : ℕ) : ℕ → ((ℕ → Prop) → Prop) → Prop
  | leaf {r W} : fixedClique N x m W → Tree N x m r W
  | split {r W} (z : ℕ) :
      Tree N x m r (fun R => W R ∧ z ∈ family N R) →
      Tree N x m r (fun R => W R ∧ z ∉ family N R) → Tree N x m (r+1) W

private theorem read_bit {R : ℕ → Prop} (p : ℕ) (h : ¬R 0) :
    120*p+3 ∉ family N R ↔ R p := by
  by_cases hp : p = 0
  · subst p
    have mem : 3 ∈ family N R :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨1,by
        unfold column
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> omega,by omega⟩)))
    simp [h,mem]
  have eq := congrFun (columns (N:=N) h).2 p
  have pos : 0 < p := by omega
  simpa only [readQ,pos,true_and] using Iff.of_eq eq

private theorem common_four {C : Finset ℕ} {W : (ℕ → Prop) → Prop} (inc : StrictMono x)
    (card : C.card = 4) (good : ∀ i ∈ C, i < m ∧ ∀ R, W R → x i ∈ resSumset (family N R) 3) :
    fixedClique N x m W := by
  let f := C.orderEmbOfFin card
  have p (i : Fin 4) := good _ (C.orderEmbOfFin_mem card i)
  have a : f 0 < f 1 := f.strictMono (by decide)
  have b : f 1 < f 2 := f.strictMono (by decide)
  have c : f 2 < f 3 := f.strictMono (by decide)
  exact ⟨x (f 0), x (f 1), x (f 2), x (f 3), inc a, inc b, inc c,
    ⟨_,_,a,(p 1).1,rfl⟩, ⟨_,_,a.trans b,(p 2).1,rfl⟩, ⟨_,_,b,(p 2).1,rfl⟩,
    ⟨_,_,a.trans (b.trans c),(p 3).1,rfl⟩, ⟨_,_,b.trans c,(p 3).1,rfl⟩,
    ⟨_,_,c,(p 3).1,rfl⟩,fun R h => ⟨(p 0).2 R h,(p 1).2 R h,(p 2).2 R h,(p 3).2 R h⟩⟩

private theorem build_tree (offer : Offer (source N) Q d t) (inc : StrictMono x)
    (bound : ∀ i < m, x i < line (pp t 0)) {W : (ℕ → Prop) → Prop}
    (comp : ∀ R, W R → ¬ R 0 ∧ pairs R = pairs Q)
    {C : Finset ℕ} (num : C.card + r = 4)
    (good : ∀ i ∈ C, i < m ∧ ∀ R, W R → x i ∈ resSumset (family N R) 3)
    (sz : m = 2*d+5) : Tree N x m r W := by
  induction r generalizing C W with
  | zero => exact Tree.leaf (common_four inc (by omega : C.card = 4) good)
  | succ r ih =>
    let U := range m \ C
    have remain : 2*d+2 ≤ U.card := by
      have sub : C ⊆ range m := fun i hi => mem_range.mpr (good i hi).1
      rw [show U = range m \ C from rfl,card_sdiff_of_subset sub,card_range]
      omega
    obtain ⟨V,sub,eq⟩ := exists_subset_card_eq remain
    let f := V.orderEmbOfFin eq
    have mem (i : Fin (2*d+2)) : f i ∈ U := sub (V.orderEmbOfFin_mem eq i)
    have early (i) := mem_range.mp (mem_sdiff.mp (mem i)).1
    rcases ask offer inc bound f f.strictMono early with hit | ⟨a,c,p,point⟩
    · obtain ⟨a,b,c,e,ab,bc,ce,va,vb,vc,ve,u,v,w,i,j,k⟩ := hit
      exact Tree.leaf ⟨a,b,c,e,ab,bc,ce,u,v,w,i,j,k,
        fun _ _ => ⟨lift_vertex va,lift_vertex vb,lift_vertex vc,lift_vertex ve⟩⟩
    have advance (i) (B : (ℕ → Prop) → Prop) (sub : ∀ R, B R → W R)
        (cert : ∀ R, B R → x (f i) ∈ resSumset (family N R) 3) : Tree N x m r B := by
      apply ih (C:=insert (f i) C) (fun R h => comp R (sub R h))
      · rw [card_insert_of_notMem (mem_sdiff.mp (mem i)).2]
        omega
      · intro j hj
        rcases mem_insert.mp hj with rfl | old
        · exact ⟨early i,cert⟩
        · exact ⟨(good j old).1,fun R h => (good j old).2 R (sub R h)⟩
    apply Tree.split (120*p+3)
    · apply advance a _ (fun _ h => h.1)
      intro R h
      have inv := comp R h.1
      exact (point R inv.2).1 (fun on' => ((read_bit (N:=N) p inv.1).mpr on') h.2)
    · apply advance c _ (fun _ h => h.1)
      intro R h
      have inv := comp R h.1
      exact (point R inv.2).2 ((read_bit (N:=N) p inv.1).mp h.2)

/-- The four probes can be chosen adaptively. The input pair data
and the challenge are fixed before any membership probes are made. -/
theorem four_bits {g : Network} {Z : ℕ → Prop} {b : ℕ}
    (hq : Layout g N b Z Q) (h : rate (family N Q) r) (inc : StrictMono x) :
    Tree N x (2*r+9) 4 (fun R => ¬R 0 ∧ pairs R = pairs Q) := by
  obtain ⟨j,late,_,small⟩ := (read_rate hq.pos).mp h (N+x (2*r+9))
  have before (i : ℕ) (hi : i < 2*r+9) : x i < line (pp j 0) := by
    have := inc hi
    have := pp_large j 0
    unfold line
    omega
  exact build_tree (transfer hq (show N ≤ j by omega) small) inc before
    (C:=∅) (fun _ p => p) (by simp) (by simp) (by omega)

end Erdos338.Four.Pair.Shift
