import Four

/-!
A necessary consequence of any uniform four-clique bound. Greedily take
the least uncovered value and cover through four times that value. Each
new centre lies strictly beyond the preceding interval. If the process
reaches the proposed input size, recovery contradicts the clique bound.
No hypothesis about the ordinary order is used.
-/
set_option autoImplicit false
namespace Erdos338.Four

private theorem allGaps {x : ℕ → ℕ} (step : ∀ i, 4*x i < x (i+1)) :
    ∀ i j, i < j → 4*x i < x j := by
  have mono : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro n
    have := step n
    omega
  exact fun i j ij => (step i).trans_le (mono.monotone ij)

/-- The arbitrary lower bound L ensures enough space for the first
unused term of the sequence, even if the required prefix is empty. -/
private theorem greedy (m L : ℕ) (F : ℕ → Prop) (low : ∀ n, F n → L ≤ n) :
    (∃ S : Finset ℕ, S.card < m ∧
      (∀ s ∈ S, F s) ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → 4*s < t) ∧
      ∀ n, F n → ∃ s ∈ S, s ≤ n ∧ n ≤ 4*s) ∨
    ∃ x : ℕ → ℕ, L ≤ x 0 ∧ (∀ i, 4*x i < x (i+1)) ∧ ∀ i < m, F (x i) := by
  classical
  induction m generalizing L F with
  | zero =>
    let x : ℕ → ℕ := Nat.rec L (fun _ n => 4*n+1)
    exact Or.inr ⟨x,le_rfl,fun i => Nat.lt_succ_self (4*x i),fun _ h => by omega⟩
  | succ m ih =>
    by_cases nonempty : ∃ n, F n
    case neg =>
      refine Or.inl ⟨∅,by simp,by simp,by simp,?_⟩
      exact fun n hn => (nonempty ⟨n,hn⟩).elim
    let s := Nat.find nonempty
    have hs : F s := Nat.find_spec nonempty
    have least {n : ℕ} (hn : F n) : s ≤ n := Nat.find_min' nonempty hn
    let rest := fun n => F n ∧ 4*s < n
    rcases ih (4*s+1) rest (fun _ h => h.2) with
      ⟨S,sz,centres,sep,cover⟩ | ⟨x,start,step,hit⟩
    · have fresh : s ∉ S := by
        intro h
        have := (centres _ h).2
        omega
      left
      refine ⟨insert s S,?_,?_,?_,?_⟩
      · rw [Finset.card_insert_of_notMem fresh]
        omega
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | old
        · exact hs
        · exact (centres t old).1
      · intro a ha b hb ab
        rcases Finset.mem_insert.mp ha with ea | sa <;>
          rcases Finset.mem_insert.mp hb with eb | sb
        · omega
        · rw [ea]
          exact (centres _ sb).2
        · have := (centres _ sa).2
          omega
        · exact sep _ sa _ sb ab
      · intro n hn
        by_cases inside : n ≤ 4*s
        · exact ⟨s,Finset.mem_insert_self _ _,least hn,inside⟩
        obtain ⟨a,ha,an,na⟩ := cover n ⟨hn,by omega⟩
        exact ⟨a,Finset.mem_insert_of_mem ha,an,na⟩
    · let y : ℕ → ℕ := Nat.rec s (fun i _ => x i)
      refine Or.inr ⟨y,low s hs,?_,?_⟩
      · rintro (_|i)
        · exact start
        · exact step i
      · rintro (_|i) hi
        · exact hs
        · exact (hit i (by omega)).1

variable {A : Set ℕ} {h m : ℕ}

/-- Greedy centres are themselves failed collision labels. Their closed
intervals are disjoint, and the number of centres is strictly below m.
In particular no such forcing assertion is possible at m = 0. -/
theorem bandsStrict (force : ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, collision A h (x i)) → tetrahedron A h x m) :
    ∃ S : Finset ℕ, S.card < m ∧
      (∀ s ∈ S, collision A h s ∧ s ∉ resSumset A h) ∧
      (∀ s ∈ S, ∀ t ∈ S, s < t → 4*s < t) ∧
      ∀ n, collision A h n → n ∉ resSumset A h → ∃ s ∈ S, s ≤ n ∧ n ≤ 4*s := by
  let F := fun n => collision A h n ∧ n ∉ resSumset A h
  rcases greedy m 0 F (fun n _ => Nat.zero_le n) with
    ⟨S,sz,centres,sep,cover⟩ | ⟨x,_,step,hit⟩
  · exact ⟨S,sz,centres,sep,fun n c bad => cover n ⟨c,bad⟩⟩
  · have gap := allGaps step
    have mono : StrictMono x := by
      intro i j ij
      have := gap i j ij
      omega
    obtain ⟨a,b,c,d,ab,bc,cd,_,_,_,vd,eab,eac,ebc,ead,ebd,ecd⟩ :=
      force x mono (fun i hi => (hit i hi).1)
    obtain ⟨i,hi,eq⟩ := recover gap ab bc cd eab eac ebc ead ebd ecd
    exact ((hit i hi).2 (eq.symm ▸ vd)).elim

/-- A clique bound m entails a cover by at most m−1 intervals [s,4s]. -/
theorem bands (force : ∀ x : ℕ → ℕ, StrictMono x →
    (∀ i < m, collision A h (x i)) → tetrahedron A h x m) :
    ∃ S : Finset ℕ, S.card ≤ m-1 ∧
      (∀ s ∈ S, collision A h s ∧ s ∉ resSumset A h) ∧
      ∀ n, collision A h n → n ∉ resSumset A h → ∃ s ∈ S, s ≤ n ∧ n ≤ 4*s := by
  obtain ⟨S,sz,centres,_,cover⟩ := bandsStrict force
  exact ⟨S,by omega,centres,cover⟩

end Erdos338.Four
