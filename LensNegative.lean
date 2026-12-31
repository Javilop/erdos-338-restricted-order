import LensRank
import LensUnique

/-! Only the converse uses the hypothesis about other ways of forming
a long sum. The positive game is in LensForce and does not import this file. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens
variable {P Q H : ℕ → Prop}

/-- Unbounded minimum ranks give late meetings of the two columns. -/
theorem late_meet (sp : uniqueSix P) (sep : separated P Q)
    (fin : ∃ K, ∀ i, H i → i ≤ K) (large : ¬∃ r, bound P Q H r) (N : ℕ) :
    ∃ t, N ≤ t ∧ P t ∧ Q t := by
  obtain ⟨d,f,hf⟩ := sep
  obtain ⟨B,hB⟩ := mix_bound sp fin
  by_contra! h
  let L := B+N+1
  let c : ℕ → Fin d × Fin (L+1) :=
    fun i => (f i, ⟨min i L, Nat.lt_succ_of_le (min_le_right i L)⟩)
  apply large
  refine ⟨_,of_colouring c ?_⟩
  rintro y t ⟨py,pt,⟨a,b,qa,qb,ne,eq⟩,x,z,px,pz,xy,yz,zt,issue⟩ same
  have colour : f y = f t := congrArg Prod.fst same
  have trunc : min y L = min t L := congrArg (fun e => e.2.val) same
  have big : B+N < t := by unfold L at trunc; omega
  rcases issue with far | bad
  · have ht := hf y t py pt colour (by omega) a b qa qb ne eq
    rcases ht with ⟨_,rfl⟩ | ⟨rfl,_⟩
    · exact h _ (by omega) pt qb
    · exact h _ (by omega) pt qa
  · have := hB x y z t px (Or.inr py) pz (Or.inr pt) xy yz zt bad
    omega

/-- A late obstruction at budget three and a universal four-term
construction determine the other order exactly. -/
theorem different {A : Set ℕ} (up : HasRestrictedOrder A 4)
    (miss : ∀ M, ∃ n, M ≤ n ∧ n ∉ resSumset A 3) : restrictedOrder A = 4 := by
  have low : ((4 : ℕ) : ℕ∞) ≤ restrictedOrder A := by
    refine le_iInf fun t => le_iInf fun ht => ENat.natCast_le_natCast.mpr ?_
    by_contra! less
    obtain ⟨M,tail⟩ := Filter.eventually_atTop.mp ht
    obtain ⟨n,hn,bad⟩ := miss M
    obtain ⟨s,sub,sz,eq⟩ := tail n hn
    exact bad ⟨s,sub,by omega,eq⟩
  simpa using le_antisymm (restrictedOrder_le up) low

end Erdos338.Four.Lens
