import ShiftStrategy

/-!
For the input of Strategy, even three additional membership answers
at the minimal core cannot certify four vertices. Every candidate
vertex uses a different bit. Changing that bit alone preserves both
column observations and destroys that vertex.
-/
set_option autoImplicit false
namespace Erdos338.Four.Pair.Shift.FourBits
open Strategy Finset

variable {N b L m a c d e i j : ℕ}

def address (L i : ℕ) := 120 * pp (L+i) 0 + 3

theorem label (L i : ℕ) : x L i = address L i + 11 := by
  unfold x line address
  omega

private theorem adjacent {y : ℕ} (lt : y < x L j) (edgeY : edge (x L) m y (x L j)) :
    ∃ i < m, x L i = y := by
  obtain ⟨i,k,ik,km,eq⟩ := edgeY
  rcases Nat.lt_trichotomy k j with h|h|h
  · have := gap L k j h
    have := strict L ik
    omega
  · subst k
    exact ⟨i,ik.trans km,by omega⟩
  · have := gap L j k h
    omega

/-- All four vertices, in the same order, are original inputs. -/
theorem recover_all (fit : fits L m a c d e) :
    (∃ i < m, x L i = a) ∧ (∃ i < m, x L i = c) ∧
    (∃ i < m, x L i = d) ∧ (∃ i < m, x L i = e) := by
  obtain ⟨ac,cd,de,u,v,w,p,q,r⟩ := fit
  obtain ⟨j,jm,rfl⟩ := Four.recover (gap L) ac cd de u v w p q r
  exact ⟨adjacent (ac.trans (cd.trans de)) p,adjacent (cd.trans de) q,
    adjacent de r,j,jm,rfl⟩

private theorem away (g : Network) {p z : ℕ} (ne : z ≠ 120*p+3) :
    z ∈ family N (Ambiguity.add g N b (fun _ => False) (fun n => n=p)) ↔
      z ∈ family N (core g N b) := by
  unfold family basis
  simp only [Set.mem_ofPred_eq]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl ?_)))
  apply exists_congr
  intro t
  by_cases eq : z = 3*t
  · by_cases digit : t%40 = 1
    · have off : t/40 ≠ p := by omega
      simp only [column,Ambiguity.add,hub_empty,off,or_false]
    · simp [column,digit]
  · simp [eq]

/-- Every input has a one-bit adversary. Its basis loses exactly the
indicated element of the minimal basis, preserving all observed data. -/
theorem change_one (g : Network) (hb : 0 < b) (bb : b < 17)
    (start : N ≤ L) (i : ℕ) :
    ∃ Q, Layout g N b (fun _ => False) Q ∧ data g N b Q ∧
      address L i ∈ family N (core g N b) ∧
      (∀ z, z ∈ family N Q ↔ z ∈ family N (core g N b) ∧ z ≠ address L i) ∧
      x L i ∉ resSumset (family N Q) 3 := by
  let D (n : ℕ) := n = pp (L+i) 0
  let Q := Ambiguity.add g N b (fun _ => False) D
  have ni : N ≤ L+i := by omega
  have lay : Layout g N b (fun _ => False) Q := by
    apply (Ambiguity.two_cells (D:=D) (Z:=fun _ => False) hb bb id id
      (show Touch g (L+i) (L+i) from Or.inl rfl) ?_).1
    exact fun _ h => ⟨L+i,0,ni,Nat.zero_le _,Or.inl rfl,h⟩
  have positive : 0 < pp (L+i) 0 := by have := pp_large (L+i) 0; omega
  have present : address L i ∈ family N (core g N b) := by
    by_contra miss
    have hit : readQ (family N (core g N b)) (pp (L+i) 0) := ⟨positive,miss⟩
    rw [(columns (N:=N) (minimal g N bb).pos).2] at hit
    exact core_away hb bb hit (pp_mod _ _)
  have hidden : address L i ∉ family N Q := by
    have hit : readQ (family N Q) (pp (L+i) 0) := by
      rw [(columns (N:=N) lay.pos).2]
      exact Or.inr rfl
    exact hit.2
  refine ⟨Q,lay,observations lay,present,?_,?_⟩
  · intro z
    by_cases hz : z = address L i
    · simp [hz,hidden]
    · exact (away (N:=N) (b:=b) (p:=pp (L+i) 0) g hz).trans (and_iff_left hz).symm
  · exact (Ambiguity.row_failure (g:=g) (Z:=fun _ => False) (D:=D)
      hb bb ni (Nat.zero_le _)).mpr (Or.inr rfl)

private theorem card_four {S : Finset ℕ} (aS : a ∈ S) (cS : c ∈ S)
    (dS : d ∈ S) (eS : e ∈ S) (ac : a < c) (cd : c < d) (de : d < e) :
    4 ≤ S.card := by
  have sub : ({a,c,d,e} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have sz : ({a,c,d,e} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals
      simp only [mem_insert,mem_singleton]
      omega
  exact sz ▸ card_le_card sub

/-- Every sufficient set of queries at the minimal basis contains
the four distinct addresses of the four returned vertices. -/
theorem necessary (g : Network) (hb : 0 < b) (bb : b < 17) (start : N ≤ L)
    (S : Finset ℕ) (fit : fits L m a c d e)
    (works : ∀ Q, Layout g N b (fun _ => False) Q → data g N b Q →
      (∀ z ∈ S, z ∈ family N Q ↔ z ∈ family N (core g N b)) →
      a ∈ resSumset (family N Q) 3 ∧ c ∈ resSumset (family N Q) 3 ∧
      d ∈ resSumset (family N Q) 3 ∧ e ∈ resSumset (family N Q) 3) :
    4 ≤ S.card := by
  have required (i : ℕ) (h : x L i = a ∨ x L i = c ∨ x L i = d ∨ x L i = e) :
      address L i ∈ S := by
    by_contra absent
    obtain ⟨Q,lay,same,_,exactly,bad⟩ := change_one g hb bb start i
    have unchanged (z : ℕ) (hz : z ∈ S) : z ∈ family N Q ↔ z ∈ family N (core g N b) := by
      have ne : z ≠ address L i := fun eq => absent (eq ▸ hz)
      exact (exactly z).trans (and_iff_left ne)
    obtain ⟨va,vc,vd,ve⟩ := works Q lay same unchanged
    apply bad
    rcases h with ha|hc|hd|he
    · exact ha.symm ▸ va
    · exact hc.symm ▸ vc
    · exact hd.symm ▸ vd
    · exact he.symm ▸ ve
  obtain ⟨⟨i,_,hi⟩,⟨j,_,hj⟩,⟨k,_,hk⟩,⟨l,_,hl⟩⟩ := recover_all fit
  have si := required i (Or.inl hi)
  have sj := required j (Or.inr (Or.inl hj))
  have sk := required k (Or.inr (Or.inr (Or.inl hk)))
  have sl := required l (Or.inr (Or.inr (Or.inr hl)))
  have ac := fit.1
  have cd := fit.2.1
  have de := fit.2.2.1
  rw [label] at hi hj hk hl
  exact card_four si sj sk sl (by omega) (by omega) (by omega)

/-- No transcript on at most three membership questions can certify a
common output. The queried positions may be any finite set, in particular
those on the minimal-basis branch of an adaptive decision procedure. -/
theorem lower (g : Network) (hb : 0 < b) (bb : b < 17) (start : N ≤ L)
    (m : ℕ) (S : Finset ℕ) (small : S.card ≤ 3) :
    ¬ ∃ a c d e, fits L m a c d e ∧
      ∀ Q, Layout g N b (fun _ => False) Q → data g N b Q →
        (∀ z ∈ S, z ∈ family N Q ↔ z ∈ family N (core g N b)) →
        a ∈ resSumset (family N Q) 3 ∧ c ∈ resSumset (family N Q) 3 ∧
        d ∈ resSumset (family N Q) 3 ∧ e ∈ resSumset (family N Q) 3 := by
  rintro ⟨a,c,d,e,fit,works⟩
  have := necessary g hb bb start S fit works
  omega

end Erdos338.Four.Pair.Shift.FourBits
