import LensWindow

/-! A one-section decision on a promise class. No promise about the order,
the existence of vertices or the location of exceptions occurs in the test. -/
set_option autoImplicit false
namespace Erdos338.Four.Lens.Window

variable {N M : ℕ} {S T : ℕ → Prop}

/-- Only the input set and the packet parameter are used in this observation. -/
def probe (B : Set ℕ) (N : ℕ) : Prop :=
  sectionBound (readP B) (readQ B) (readH B) (point N (N+1)) 1

private theorem read_probe (sub : ∀ i, S i → P N i) :
    probe (A N S) N ↔ sectionBound (P N) (Q N S) (fun _ => False) (point N (N+1)) 1 := by
  obtain ⟨p,q,h⟩ := columns (data sub)
  unfold probe A
  rw [p,q,h]

private theorem jump (pos : 0 < N) : point N 0 + point N 1 < point N (N+1) := by
  have a : 32^4 ≤ 32^(2*(N+1)) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold point
  rw [Nat.pow_succ 32 (2*(N+1))]
  omega

theorem negative_probe (pos : 0 < N) : ¬probe (A N (P N)) N := by
  intro h
  have sec := (read_probe (N:=N) (S:=P N) (fun _ hp => hp)).mp h
  let f : Fin 2 → ℕ := fun i => if i = 0 then point N 0 else point N (N+1)
  have ys : ∀ i, P N (f i) := by
    intro i
    unfold f
    split <;> exact ⟨_,rfl⟩
  have cap (i) : f i ≤ point N (N+1) := by
    unfold f
    split
    · exact (point_strict N).monotone (by omega)
    · exact le_rfl
  obtain ⟨i,j,lt,no⟩ := escape sec f ys cap
  have ei : i = 0 := Fin.ext (show i.val = 0 by omega)
  have ej : j = 1 := Fin.ext (show j.val = 1 by omega)
  rw [ei,ej] at no
  change ¬mark _ _ _ (point N 0) (point N (N+1)) at no
  have mem (l) : Q N (P N) (point N l) := Or.inr (Or.inr ⟨_,rfl⟩)
  have inc := point_strict N
  exact no ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,_,mem 0,mem (N+1),(inc (by omega : 0 < N+1)).ne,rfl⟩,
    0,point N 1,Or.inl rfl,Or.inr ⟨_,rfl⟩,lt_of_lt_of_le (by decide : 0 < 64)
      (neatP N _ ⟨0,rfl⟩).1,inc (by decide : 0 < 1),inc (by omega),Or.inl (by
        rw [Nat.zero_add]; exact jump pos)⟩

theorem sample (pos : 0 < N) (admitS : (∀ i, S i → packet N i) ∨ S = P N) :
    basisOrder (A N S) = 3 ∧
    (restrictedOrder (A N S) = 3 ↔ probe (A N S) N) ∧
    (restrictedOrder (A N S) = 4 ↔ ¬probe (A N S) N) ∧
    (probe (A N S) N → ∀ x : ℕ → ℕ, StrictMono x → (∀ i < 7, collision (A N S) 3 (x i)) →
      tetrahedron (A N S) 3 x 7) := by
  have sub : ∀ i, S i → P N i := by
    rcases admitS with h|rfl
    · exact fun i hi => (h i hi).1
    exact fun _ h => h
  refine ⟨(window_decision sub).1,?_⟩
  rcases admitS with h|rfl
  · have yes := (read_probe sub).mpr (packet_rank h _)
    obtain ⟨three,seven⟩ := packet_positive h
    exact ⟨iff_of_true three yes,iff_of_false (by rw [three]; decide) (not_not.mpr yes),
      fun _ => seven⟩
  · have no := negative_probe pos
    exact ⟨iff_of_false (by rw [other N]; decide) no,iff_of_true (other N) no,
      fun h => (no h).elim⟩

/-- Distinct packet parameters give different bases, with either answer. -/
theorem distinguish (mn : M < N) (s : ∀ i, S i → P M i) (t : ∀ i, T i → P N i) :
    A M S ≠ A N T := by
  intro e
  have ms : readP (A M S) = P M := (columns (data s)).1
  have nt : readP (A N T) = P N := (columns (data t)).1
  have h : P N (point M 0) := (ms.symm.trans ((congrArg readP e).trans nt)) ▸
    (show P M (point M 0) from ⟨0,rfl⟩)
  obtain ⟨i,eq⟩ := h
  have bigger : point N 0 ≤ point N i := (point_strict N).monotone (Nat.zero_le _)
  have pow : 32^(2*(M+1)) < 32^(2*(N+1)) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold point at eq bigger
  omega

end Erdos338.Four.Lens.Window
