import ShiftForce
import PairRead

/-!
The four-vertex theorem is applied to an arbitrary second column. Only
the converse, in a separate lemma, needs an obstruction to membership.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift

variable {g : Network} {N b n d : ℕ} {Z Q : ℕ → Prop}

theorem source_pos (h : source N n) : 0 < n := by
  obtain ⟨i,k,_,_,rfl⟩ := h
  have := pp_large i k
  omega

theorem columns (h : ¬Q 0) :
    readP (family N Q) = source N ∧ readQ (family N Q) = Q := by
  have p0 : ¬source N 0 := fun h => (Nat.lt_irrefl 0) (source_pos h)
  have both := readBack (E:=fun _ => False) (W:=fun _ => False) p0 h
  exact ⟨both.1,both.2.1⟩

theorem three (ok : test (family N Q) 3) : restrictedOrder (family N Q) = 3 := by
  have ho : HasOrder (family N Q) 3 :=
    ordinary (source N) Q (fun _ => False) (fun _ => False)
  have least := leastThree (source N) Q (fun _ => False) (fun _ => False)
  exact ((Four.eq_order _ ⟨3,ho⟩).mpr ⟨3,ho,least,ok⟩).trans
    (orderValue (source N) Q (fun _ => False) (fun _ => False))

private theorem missing (hq : Layout g N b Z Q)
    (unbounded : ∀ M, ∃ i, M ≤ i ∧ Z i) (M : ℕ) :
    ∃ n, M ≤ n ∧ n ∉ resSumset (family N Q) 3 := by
  obtain ⟨i,hi,zi⟩ := unbounded (N+M)
  have hp : source N (pp i 0) := ⟨i,0,by omega,by omega,rfl⟩
  have pos := source_pos hp
  have hit : Q (pp i 0) :=
    hq.contains _ (Or.inr ⟨i,0,by omega,by omega,zi,Or.inl rfl⟩)
  have bad : Fail (source N) Q (fun _ => False) (fun _ => False) (pp i 0) := by
    refine ⟨hp,hit,?_⟩
    rintro ⟨_,_,_,falseTag,_⟩
    exact falseTag
  refine ⟨_,?_,obstruction pos bad⟩
  have := pp_large i 0
  unfold line
  omega

theorem four (hq : Layout g N b Z Q)
    (unbounded : ∀ M, ∃ i, M ≤ i ∧ Z i) :
    restrictedOrder (family N Q) = 4 := by
  have up : restrictedOrder (family N Q) ≤ ((4 : ℕ) : ℕ∞) :=
    restrictedOrder_le (fourTerms (source N) Q (fun _ => False) (fun _ => False))
  have dn : ((4 : ℕ) : ℕ∞) ≤ restrictedOrder (family N Q) := by
    refine le_iInf fun t => le_iInf fun h => ENat.natCast_le_natCast.mpr ?_
    by_contra! less
    obtain ⟨M,tail⟩ := Filter.eventually_atTop.mp h
    obtain ⟨n,hn,bad⟩ := missing hq unbounded M
    obtain ⟨s,sub,sz,eq⟩ := tail n hn
    exact bad ⟨s,sub,by omega,eq⟩
  simpa using le_antisymm up dn

end Erdos338.Four.Pair.Shift
