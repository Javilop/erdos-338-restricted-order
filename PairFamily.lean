import PairRead
import PairExamples
import PairPowers

/-!
Two infinite sequences of bases built on the same primary columns.
Every shadow is unbounded, and no two shadows in either sequence agree.
The positive sequence admits a single bound on the four-clique test.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair
noncomputable section

def varied (U : ℕ → ℕ → Prop) : Prop :=
  Function.Injective (fun i => basis powers powers twoTags (U i)) ∧
  Function.Injective (fun i => shadow powers powers twoTags (U i)) ∧
  ∀ i, UnboundedData (shadow powers powers twoTags (U i)) ∧
       UnboundedData (U i) ∧ UnboundedData (fun v => ¬ U i v)

def member (W : ℕ → Prop) := basis powers powers twoTags W

/-- At every index the two ordinary orders are three. On one side
any 41 labels suffice and the restricted order is three. On the other
side it is four. Both conclusions use the same test from the set. -/
theorem both :
    ∃ U V : ℕ → ℕ → Prop, varied U ∧ varied V ∧
      ∀ i, basisOrder (member (U i)) = 3 ∧ basisOrder (member (V i)) = 3 ∧
        fromSet (member (U i)) ∧ ¬ fromSet (member (V i)) ∧
        (∀ x : ℕ → ℕ, StrictMono x → tetrahedron (member (U i)) 3 x 41) ∧
        restrictedOrder (member (U i)) = 3 ∧ restrictedOrder (member (V i)) = 4 := by
  have inf : UnboundedData powers := by
    intro m
    obtain ⟨n,h,b⟩ := powers_unbounded m
    exact ⟨n,b,h⟩
  have p0 : ¬powers 0 := fun p => (by have := powers_low 0 p; omega)
  obtain ⟨U,au,du,pu⟩ := positiveExamples powers_b4 powers_low inf
  obtain ⟨V,av,dv,pv⟩ := negativeExamples powers_b4 powers_low inf
  refine ⟨U,V,⟨au,du,fun i => (pu i).2⟩,⟨av,dv,fun i => (pv i).2⟩,?_⟩
  intro i
  have ok : criterion powers powers twoTags (U i) :=
    ⟨4,by decide,(pu i).1⟩
  have bad : ¬ criterion powers powers twoTags (V i) := by
    rintro ⟨k,_,stop⟩
    exact stop ((pv i).1 k)
  have read (W : ℕ → Prop) : fromSet (member W) ↔ criterion powers powers twoTags W := by
    obtain ⟨a,b,c,d⟩ := readBack (E:=twoTags) (W:=W) p0 p0
    unfold fromSet member
    rw [a,b,c,d]
  have yes := (read (U i)).mpr ok
  have no := mt (read (V i)).mp bad
  refine ⟨orderValue _ _ _ _,orderValue _ _ _ _,yes,no,
    fun _ inc => force powers_b4 (by decide : 0 < 4) (pu i).1 inc,?_,?_⟩
  · exact (exactOrders powers_b4 powers_b4 p0 p0).2.1.mpr yes
  · exact (exactOrders powers_b4 powers_b4 p0 p0).2.2.mpr no

end
end Erdos338.Four.Pair
