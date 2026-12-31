import LensWindowData
import LensFill
import LensDecision

/-! A family with arbitrary optional addresses. A low section of the matrix
is common to positive and negative instances. In the latter, the entire
initial packet of collisions can fail. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens.Window
open Mask
variable {N y t : ℕ} {S : ℕ → Prop}

theorem optional (sub : ∀ i, S i → P N i) : neat S :=
  fun i h => neatP N i (sub i h)

theorem data (sub : ∀ i, S i → P N i) :
    Columns (P N) (Q N S) (fun _ => False) :=
  ⟨fun h => (by decide : ¬64 ≤ 0) (neatP N 0 h).1,
   Mask.nonzero (neatPacket N) (optional sub),id,fun _ _ => id,fun _ _ => id⟩

private theorem multiples (py : P N y) (pt : P N t) : (y+t)%32 = 0 := by
  have := (neatP N _ py).2
  have := (neatP N _ pt).2
  omega

private theorem direct (sub : ∀ i, S i → P N i)
    (py : P N y) (pt : P N t) (far : 2*y < t)
    {i j : ℕ} (a : Q N S i) (b : Q N S j) (eq : i+j=y+t) :
    S i ∧ S j := by
  rcases split_col (neatPacket N) (optional sub) a b (eq.symm ▸ multiples py pt) with done | ⟨h,k⟩
  · exact done
  · have := big_pair py far
    have := active_bound h
    have := active_bound k
    omega

theorem distinct (sub : ∀ i, S i → P N i) : separated (P N) (Q N S) := by
  refine ⟨1,fun _ => 0,?_⟩
  intro y t py pt _ far i j a b _ eq
  obtain ⟨si,sj⟩ := direct sub py pt far a b eq
  exact unique_pair py pt (sub _ si) (sub _ sj) eq

private theorem emptyH : ∃ K : ℕ, ∀ i, False → i ≤ K := ⟨0,fun _ h => h.elim⟩

theorem window_decision (sub : ∀ i, S i → P N i) :
    basisOrder (A N S) = 3 ∧
    (restrictedOrder (A N S) = basisOrder (A N S) ↔ criterion (A N S)) ∧
    (¬criterion (A N S) → restrictedOrder (A N S) = 4) :=
  decision (data sub) (even N) (sparse N) (distinct sub) emptyH

theorem packet_rank (sub : ∀ i, S i → packet N i) :
    bound (P N) (Q N S) (fun _ => False) 1 := by
  have ok : ∀ y t, mark (P N) (Q N S) (fun _ => False) y t →
      (0 : Fin 1) ≠ 0 := by
    rintro y t ⟨py,pt,⟨i,j,a,b,_,eq⟩,x,z,_,_,_,yz,_,h⟩
    rcases h with far | ⟨h,_,bad,_⟩
    · have lt : 2*y < t := by omega
      obtain ⟨si,sj⟩ := direct (fun k hk => (sub k hk).1) py pt lt a b eq
      have := (sub _ si).2
      have := (sub _ sj).2
      have := big_pair py lt
      omega
    · exact bad.elim
  simpa only [Fintype.card_fin] using of_colouring (fun _ => (0 : Fin 1)) ok

theorem packet_positive (sub : ∀ i, S i → packet N i) :
    restrictedOrder (A N S) = 3 ∧
    ∀ x : ℕ → ℕ, StrictMono x → (∀ i < 7, collision (A N S) 3 (x i)) →
      tetrahedron (A N S) 3 x 7 := by
  have cols := data (N:=N) (S:=S) (fun i h => (sub i h).1)
  have ok := safe_of_six (sparse N)
  have small := packet_rank sub
  exact ⟨positive cols (even N) ok emptyH ((read cols).mpr ⟨1,small⟩),
    fun _ inc hits => force cols (even N) ok small inc hits⟩

/-- For any choice of optional addresses, a *single* rank-one section
serves the entire packet, regardless of the eventual answer. -/
theorem first_section (N : ℕ) (S : ℕ → Prop) :
    sectionBound (P N) (Q N S) (fun _ => False) (point N N) 1 := by
  let f : Fin (point N N+1) → Fin 1 := fun _ => 0
  let I : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1
  refine ⟨I.submatrix f f, (Matrix.rank_submatrix_le I f f).trans
    (I.rank_le_card_width.trans (le_of_eq (Fintype.card_fin 1))),?_,?_⟩
  · intro i _
    simp [I]
  · rintro y t ⟨py,_,_,x,z,_,_,_,yz,_,h⟩
    rcases h with far | ⟨h,_,bad,_⟩
    · have := big_pair py (show 2*y.val < t.val by omega)
      omega
    · exact bad.elim

theorem toggle (sub : ∀ i, S i → P N i) (p : P N y) :
    row y ∉ resSumset (A N S) 3 ↔ S y := by
  have r : Q N S y ↔ S y :=
    read_col (neatPacket N) (optional sub) (neatP N _ p).2
  exact ⟨fun h => by
    by_contra no
    exact h ((supply (data sub)).right p (mt r.mp no)),
    fun h => fails (data sub) p (r.mpr h)⟩

theorem collides (N : ℕ) (S : ℕ → Prop) (i : ℕ) :
    collision (A N S) 3 (row (point N i)) := by
  have pos : 0 < point N i := lt_of_lt_of_le (by decide : 0 < 64)
    (neatP N _ ⟨i,rfl⟩).1
  have a : 1 ∈ A N S := Or.inl rfl
  have b : 600 * point N i ∈ A N S := center_mem pos id
  refine ⟨{1,1,600*point N i},?_,?_,?_,?_⟩
  · simp [a,b,pos]
  · simp
  · simp
  · simp [row]; omega

/-- The entire pair-sum support is independent of every optional bit
in the packet. All the indicated totals are collisions whatever the bit. -/
theorem hidden (sub : ∀ i, S i → packet N i) :
    upperSum (Q N S) = upperSum (Q N (fun _ => False)) ∧
    ∀ i ≤ N, collision (A N S) 3 (row (point N i)) ∧
      (row (point N i) ∉ resSumset (A N S) 3 ↔ S (point N i)) :=
  ⟨Mask.fixed (neatPacket N) (optional (N:=N) (S:=S) (fun k h => (sub k h).1)) sub,
   fun i _ => ⟨collides _ _ _,toggle (N:=N) (S:=S) (fun k h => (sub k h).1) ⟨i,rfl⟩⟩⟩

theorem other (N : ℕ) : restrictedOrder (A N (P N)) = 4 := by
  apply different (four (data (N:=N) (S:=P N) (fun _ h => h)))
  intro M
  refine ⟨row (point N M),?_,(toggle (N:=N) (S:=P N) (fun _ h => h) ⟨M,rfl⟩).mpr ⟨M,rfl⟩⟩
  have mp : M ≤ point N M := (point_strict N).id_le M
  unfold row
  omega

theorem other_prefix (N : ℕ) :
    restrictedOrder (A N (P N)) = 4 ∧
    (∀ i ≤ N, row (point N i) ≤ row (point N N) ∧
      collision (A N (P N)) 3 (row (point N i)) ∧
      row (point N i) ∉ resSumset (A N (P N)) 3) ∧
    ∀ x : ℕ → ℕ, StrictMono x → (∀ i < 7, collision (A N (P N)) 3 (x i)) →
      (∀ i < 7, x i ≤ row (point N N)) → tetrahedron (A N (P N)) 3 x 7 := by
  refine ⟨other N,?_,fun _ inc hits cap => local_force (data (fun _ h => h))
    (even N) (safe_of_six (sparse N)) (first_section N (P N)) inc hits cap⟩
  intro i hi
  refine ⟨?_,collides _ _ _,(toggle (N:=N) (S:=P N) (fun _ h => h) ⟨i,rfl⟩).mpr ⟨i,rfl⟩⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 600 ((point_strict N).monotone hi)) _

end Erdos338.Four.Lens.Window
