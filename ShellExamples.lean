import ShellTags

/-!
Arbitrary failure patterns, even with exactly the same marked set.
The step, prefix and shell bound never depend on the length or pattern.
-/
set_option autoImplicit false
namespace Erdos338.Four.Shell.Example
open Finset
open scoped Classical
noncomputable section

def offset (i : ℕ) := 3 * 16^(i+1)
def anchor (t : ℕ) := offset (t+1)
def site (t i : ℕ) := anchor t + offset i

/-- Two omissions are permanent. The third, isolated omission has two positions. -/
def hole (t : ℕ) (D : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ i < t, n = site t i + 3 ∨ n = site t i + 6 ∨ (n = site t i + 12 ∧ D i) ∨ (n = site t i + 18 ∧ ¬D i)

def base (t : ℕ) (D : ℕ → Prop) : Set ℕ :=
  {n | n = 1 ∨ n = 4 ∨ n = 10 ∨ (0 < n ∧ n%3 = 0 ∧ ¬hole t D n)}

variable {t i j n : ℕ} {D : ℕ → Prop}

theorem big (i : ℕ) : 48 ≤ offset i := by
  have a : 16^1 ≤ 16^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold offset
  norm_num at a
  omega

theorem jump (ij : i < j) : 16 * offset i ≤ offset j := by
  have a : 16^(i+1+1) ≤ 16^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ 16 (i+1)] at a
  unfold offset
  omega

theorem room (t : ℕ) : 768 ≤ anchor t :=
  le_trans (show 768 ≤ 16 * offset 0 by decide) (jump (Nat.succ_pos t))

theorem site_mod (t i : ℕ) : site t i % 3 = 0 := by
  unfold site anchor offset
  omega

theorem site_pos (t i : ℕ) : 0 < site t i := by
  have := big i
  unfold site
  omega

theorem apart (ij : i < j) : site t i + 300 < site t j := by
  have := jump ij
  have := big i
  unfold site
  omega

theorem small (it : i < t) : site t i + 20 ≤ 2*anchor t := by
  have a : 16*offset i ≤ anchor t := jump (by omega)
  have := big i
  unfold site
  omega

theorem unique {v : ℕ} (a : site t i ≤ v) (b : v ≤ site t i + 24)
    (c : site t j ≤ v) (d : v ≤ site t j + 24) : i = j := by
  rcases lt_trichotomy i j with f|f|f
  · have := apart (t:=t) f
    omega
  · exact f
  · have := apart (t:=t) f
    omega

theorem initial {a : ℕ} (ha : a < 13) (pa : 0 < a) (ra : a%3 = 0) :
    a ∈ base t D := by
  refine Or.inr (Or.inr (Or.inr ⟨pa,ra,?_⟩))
  rintro ⟨l,_,step⟩
  have := room t
  unfold site at step
  omega

theorem initialData (t : ℕ) (D : ℕ → Prop) : Prefix (base t D) 3 3 9 13 := by
  have tag1 : 1 ∈ base t D := Or.inl rfl
  have tag4 : 4 ∈ base t D := Or.inr (Or.inl rfl)
  have tag10 : 10 ∈ base t D := Or.inr (Or.inr (Or.inl rfl))
  have m9 : 9 ∈ base t D := initial (by decide) (by decide) (by decide)
  have m12 : 12 ∈ base t D := initial (by decide) (by decide) (by decide)
  intro r rr
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨{9},by simp [m9],by decide,by decide⟩
  · exact ⟨{10},by simp [tag10],by decide,by decide⟩
  · exact ⟨{1,10},by simp [tag1,tag10],by decide,by decide⟩
  · exact ⟨{12},by simp [m12],by decide,by decide⟩
  · exact ⟨{1,12},by simp [tag1,m12],by decide,by decide⟩
  · exact ⟨{4,10},by simp [tag4,tag10],by decide,by decide⟩


theorem missing (p : 0 < n) (r : n%3 = 0) : n ∉ base t D ↔ hole t D n := by
  constructor
  · intro hn
    by_contra e
    exact hn (Or.inr (Or.inr (Or.inr ⟨p,r,e⟩)))
  · intro hn e
    rcases e with h|h|h|⟨_,_,nh⟩
    · omega
    · omega
    · omega
    · exact nh hn

theorem marked_iff : marked (base t D) 3 9 13 n ↔
    ∃ i < t, site t i + 15 ≤ n ∧ n ≤ site t i + 17 := by
  have sp : startAt 3 9 13 = 28 := by rfl
  constructor
  · rintro ⟨sn,a,b⟩
    obtain ⟨i,it,p⟩ := (missing (by omega) (by omega)).mp a
    obtain ⟨j,_,q⟩ := (missing (by omega) (by omega)).mp b
    have e : i = j := unique (v:=n - n%3 - 9) (t:=t) (by omega)
      (by omega) (by omega) (by omega)
    subst j
    exact ⟨i,it,by omega,by omega⟩
  · rintro ⟨i,it,a,b⟩
    have r := site_mod t i
    have s := big i
    have low : 48 ≤ site t i := by unfold site; omega
    refine ⟨by omega, (missing (by omega) (by omega)).mpr ?_,
      (missing (by omega) (by omega)).mpr ?_⟩
    · exact ⟨i,it,Or.inr (Or.inl (by omega))⟩
    · exact ⟨i,it,Or.inl (by omega)⟩

theorem same_marks (t : ℕ) (D E : ℕ → Prop) :
    marked (base t D) 3 9 13 = marked (base t E) 3 9 13 := by
  funext n
  exact propext (marked_iff.trans marked_iff.symm)


private theorem separate {y a b : ℕ} (ij : i < j)
    (lo : site t j + 15 ≤ b) (hi : a ≤ site t i + 17)
    (by' : b ≤ y) (ya : y - anchor t ≤ 8*(a - anchor t)) : False := by
  have := jump ij
  have := big i
  unfold site at lo hi
  omega

theorem data (t : ℕ) (D : ℕ → Prop) : Data (base t D) 3 3 9 13 (anchor t) 3 := by
  refine ⟨by decide,initialData t D,?_,?_,?_⟩
  · have := room t
    unfold startAt
    omega
  · intro n hn
    obtain ⟨i,it,p,q⟩ := marked_iff.mp hn
    have := small it
    exact ⟨by unfold site at p; omega, by omega⟩
  · intro y _ U hu
    by_cases ne : U.Nonempty
    · obtain ⟨a,ha⟩ := ne
      obtain ⟨ma,ay,ya⟩ := hu a ha
      obtain ⟨i,_,ai,ia⟩ := marked_iff.mp ma
      have sub : U ⊆ Icc (site t i + 15) (site t i + 17) := by
        intro b hb
        obtain ⟨mb,by',yb⟩ := hu b hb
        obtain ⟨j,_,bj,jb⟩ := marked_iff.mp mb
        rcases lt_trichotomy i j with ij|ij|ji
        · exact (separate ij bj ia by' ya).elim
        · subst j
          exact mem_Icc.mpr ⟨bj,jb⟩
        · exact (separate ji ai jb ay yb).elim
      have he := card_le_card sub
      rw [Nat.card_Icc] at he
      omega
    · simp [not_nonempty_iff_eq_empty.mp ne]

theorem tags (t : ℕ) (D : ℕ → Prop) :
    ∀ a ∈ base t D, a = 1 ∨ a = 4 ∨ a = 10 ∨ a%3 = 0 := by
  rintro a (h|h|h|h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h.2.1))

theorem ordinary (t : ℕ) (D : ℕ → Prop) :
    HasOrder (base t D) 3 ∧ ∀ u, HasOrder (base t D) u → 3 ≤ u := by
  refine orderThree (tags t D) (Or.inl rfl) ⟨2*anchor t,?_⟩
  intro v hv r
  have p := room t
  refine Or.inr (Or.inr (Or.inr ⟨by omega,r,?_⟩))
  rintro ⟨i,it,e⟩
  have := small it
  omega

theorem uniform (t : ℕ) (D : ℕ → Prop) :
    (∀ x : ℕ → ℕ, StrictMono x → tetrahedron (base t D) 3 x 60) ∧
    restrictedOrder (base t D) = basisOrder (base t D) :=
  ⟨fun _ inc => (data t D).clique inc,
    (data t D).orders (ordinary t D).1 (ordinary t D).2⟩


theorem pattern (D : ℕ → Prop) (it : i < t) :
    collision (base t D) 3 (site t i + 17) ∧
    (site t i + 17 ∉ resSumset (base t D) 3 ↔ D i) := by
  have pos := site_pos t i
  have r := site_mod t i
  have one : 1 ∈ base t D := Or.inl rfl
  have plus15 : site t i + 15 ∈ base t D := by
    refine Or.inr (Or.inr (Or.inr ⟨by omega,by omega,?_⟩))
    rintro ⟨j,_,hj⟩
    have e : i = j := unique (t:=t) (v:=site t i + 15) (by omega) (by omega) (by omega) (by omega)
    subst j
    omega
  by_cases bit : D i
  · have u : site t i + 3 ∉ base t D :=
      (missing (by omega) (by omega)).mpr ⟨i,it,Or.inl rfl⟩
    have v : site t i + 6 ∉ base t D :=
      (missing (by omega) (by omega)).mpr ⟨i,it,Or.inr (Or.inl rfl)⟩
    have w : site t i + 12 ∉ base t D :=
      (missing (by omega) (by omega)).mpr ⟨i,it,Or.inr (Or.inr (Or.inl ⟨rfl,bit⟩))⟩
    obtain ⟨col,bad⟩ := gapThree (tags t D) one plus15 pos r u v w
    exact ⟨col,iff_of_true bad bit⟩
  · have four : 4 ∈ base t D := Or.inr (Or.inl rfl)
    have plus12 : site t i + 12 ∈ base t D := by
      refine Or.inr (Or.inr (Or.inr ⟨by omega,by omega,?_⟩))
      rintro ⟨j,_,hj⟩
      have e : i = j := unique (t:=t) (v:=site t i + 12) (by omega) (by omega) (by omega) (by omega)
      subst j
      rcases hj with e|e|⟨_,u⟩|⟨e,_⟩
      · omega
      · omega
      · exact bit u
      · omega
    have good : site t i + 17 ∈ resSumset (base t D) 3 := by
      exact ⟨{1,4,site t i + 12},by simp [one,four,plus12],by simp,
        by simp; omega⟩
    refine ⟨?_, iff_of_false (not_not.mpr good) bit⟩
    have p : 0 < site t i + 15 := by omega
    exact ⟨{1,1,site t i + 15},by simp [one,plus15,p],by simp,by simp,by simp; omega⟩

theorem distinct (t : ℕ) : StrictMono (fun i => site t i + 17) := by
  intro i j ij
  have := apart (t:=t) ij
  dsimp
  omega

/-- The order, the prefix, every marked block and the graph bound stay
fixed while the failure pattern on the designated labels is arbitrary. -/
theorem arbitrary (t : ℕ) (D E : ℕ → Prop) :
    (∀ a < 13, a ∈ base t D ↔ a ∈ base t E) ∧
    marked (base t D) 3 9 13 = marked (base t E) 3 9 13 ∧
    (∀ x : ℕ → ℕ, StrictMono x → tetrahedron (base t D) 3 x 60) ∧
    (HasOrder (base t D) 3 ∧ ∀ u, HasOrder (base t D) u → 3 ≤ u) ∧
    restrictedOrder (base t D) = basisOrder (base t D) ∧
    StrictMono (fun i => site t i + 17) ∧
    ∀ i < t, collision (base t D) 3 (site t i + 17) ∧
      (site t i + 17 ∉ resSumset (base t D) 3 ↔ D i) := by
  refine ⟨?_,same_marks _ _ _,(uniform t D).1, ordinary t D,(uniform t D).2,
    distinct t,fun _ it => pattern D it⟩
  intro a ha
  have no (F : ℕ → Prop) : ¬hole t F a := by
    rintro ⟨i,_,e⟩
    have := room t
    unfold site at e
    omega
  simp [base,no]


end
end Erdos338.Four.Shell.Example
