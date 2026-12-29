import PairPositive

/-!
Two infinite families with identical primary columns and the same two
extra tag indices. The positive example uses translates of the primary
set. The proof tests the links of a run directly. It does not use any
statement about the location of exceptions or either order of the basis.
-/

set_option autoImplicit false
namespace Erdos338.Four.Pair

def twoTags (t : ℕ) : Prop := t ≤ 1

def UnboundedData (D : ℕ → Prop) : Prop := ∀ m, ∃ n, m < n ∧ D n

/-- A second positive example allows an entire block of free choices. -/
def plus (r v : ℕ) : Prop := v + 2 < r ∨ 2*r < v + 2

/-- The selected column is the complement of a translate of P. -/
def shifted (P : ℕ → Prop) (d v : ℕ) : Prop := ¬ P (v + 2 + d)

/-- Keep every slot off the primary column, as well as an initial segment. -/
def minus (P : ℕ → Prop) (r v : ℕ) : Prop := v + 2 < r ∨ ¬ P (v + 2)

variable {P Q E W : ℕ → Prop}

/-- The fourth predicate can be recovered solely by membership of the basis. -/
theorem readChannel (v : ℕ) : 120*v + 72 ∈ basis P Q E W ↔ W v := by
  constructor
  · rintro (eq | eq | eq | ⟨t, _, eq⟩ | ⟨b, hb, eq⟩)
    · omega
    · omega
    · omega
    · omega
    · have h := hb.2.2.2.2.2.2.2 (by omega)
      rwa [show b/40 = v by omega] at h
  · intro ok
    have hc : column P Q W (40*v+24) := by
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · intro h
        omega
      · intro h
        omega
      · intro h
        omega
      · intro _
        rwa [show (40*v+24)/40 = v by omega]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hc, by omega⟩)))

theorem basis_injective (P Q E : ℕ → Prop) : Function.Injective (basis P Q E) := by
  intro U V eq
  funext v
  apply propext
  rw [← readChannel (P := P) (Q := Q) (E := E) (W := U) v, eq, readChannel]

private theorem supply {x : ℕ} (hx : 3 ≤ x) (ok : W (x-2)) :
    Word twoTags W x 0 :=
  ⟨1, x-2, by unfold twoTags; decide, by unfold twoTags; decide, by decide, ok, by omega⟩

private theorem slot {x t : ℕ} (ok : Word twoTags W x t) : W (x-2) := by
  obtain ⟨u, v, ht, hu, lt, hv, eq⟩ := ok
  unfold twoTags at ht hu
  rwa [show x-2=v by omega]

/-- A missing slot at one endpoint protects the sum against subtraction.
Four-sum uniqueness is used here only through uniqueness of pairs. -/
private theorem inShadow (hp : B4 P) {x y : ℕ}
    (px : P x) (py : P y) (ne : x ≠ y) (miss : ¬W (x-2)) :
    shadow P P twoTags W (x+y) := by
  have pair : pairs P (x+y) := ⟨x, y, px, py, ne, rfl⟩
  refine ⟨pair, pair, ?_⟩
  rintro ⟨a, b, t, u, pa, pb, _, eq, wa, wb, _⟩
  rcases uniquePair hp pa pb px py eq with ⟨e, _⟩ | ⟨_, e⟩
  · exact miss (e ▸ slot wa)
  · exact miss (e ▸ slot wb)

private theorem outShadow (lo : ∀ n, P n → 3 ≤ n) {x y : ℕ}
    (px : P x) (py : P y) (ne : x ≠ y) (wx : W (x-2)) (wy : W (y-2)) :
    ¬ shadow P P twoTags W (x+y) := by
  intro red
  exact red.2.2 ⟨x, y, 0, 0, px, py, ne, rfl, supply (lo x px) wx,
    supply (lo y py) wy, rfl⟩

private theorem largeShadow (hp : B4 P) (inf : UnboundedData P)
    {x : ℕ} (px : P x) (miss : ¬ W (x-2)) :
    UnboundedData (shadow P P twoTags W) := by
  intro m
  obtain ⟨y, big, py⟩ := inf (x+m)
  exact ⟨x+y, by omega, inShadow hp px py (by omega) miss⟩

/-- One successful probe on every pair of separated endpoints contradicts
the three links among the last three entries of any four-entry run. -/
theorem stopByPairs (hp : B4 P) (lo : ∀ n, P n → 3 ≤ n)
    (test : ∀ x y, P x → P y → 2*x < y → W (x-2) ∨ W (y-2)) :
    ¬ Run (shadow P P twoTags W) 4 := by
  rintro ⟨w, d, u, hw, hd, cols, grow, links⟩
  obtain ⟨p, eq, row⟩ := align hp (D := shadow P P twoTags W)
    (fun _ a => a.1) (by decide) hw hd cols grow links
  let z (i : ℕ) := u i - p
  have probe (i j : ℕ) (ij : i < j) (jk : j < 4) :
      W (z i - 2) ∨ W (z j - 2) := by
    obtain ⟨a, pa⟩ := row i (by omega)
    obtain ⟨b, pb⟩ := row j jk
    have := grow i j ij jk
    exact test _ _ pa pb (by dsimp [z]; omega)
  have link (i j : ℕ) (ij : i < j) (jk : j < 4) (near : j ≤ i+2)
      (a : W (z i - 2)) (b : W (z j - 2)) : False := by
    obtain ⟨s, hs, right⟩ := links i j ij jk near
    obtain ⟨li, pi⟩ := row i (by omega)
    obtain ⟨lj, pj⟩ := row j jk
    have := grow i j ij jk
    rw [show s = (u i-p)+(u j-p) by omega] at hs
    exact outShadow lo pi pj (by omega) a b hs
  rcases probe 1 2 (by decide) (by decide) with a | b
  · rcases probe 2 3 (by decide) (by decide) with b | c
    · exact link 1 2 (by decide) (by decide) (by decide) a b
    · exact link 1 3 (by decide) (by decide) (by decide) a c
  · rcases probe 1 3 (by decide) (by decide) with a | c
    · exact link 1 2 (by decide) (by decide) (by decide) a b
    · exact link 2 3 (by decide) (by decide) (by decide) b c

/-- Even arbitrary omissions inside the block [r,2r] preserve the bound. -/
theorem blockStop (hp : B4 P) (lo : ∀ n, P n → 3 ≤ n) (r : ℕ)
    (outside : ∀ v, plus r v → W v) : ¬ Run (shadow P P twoTags W) 4 := by
  apply stopByPairs hp lo
  intro x y px py big
  have := lo x px
  have := lo y py
  by_cases small : x < r
  · exact Or.inl (outside _ (Or.inl (by omega)))
  · exact Or.inr (outside _ (Or.inr (by omega)))

theorem plusStop (hp : B4 P) (lo : ∀ n, P n → 3 ≤ n) (r : ℕ) :
    ¬ Run (shadow P P twoTags (plus r)) 4 :=
  blockStop hp lo r (fun _ ok => ok)

/-- A positive translation cannot carry two different members of P back
into P. No bound on where the four summands lie enters this argument. -/
theorem shiftedStop (hp : B4 P) (lo : ∀ n, P n → 3 ≤ n)
    {d : ℕ} (hd : 0 < d) : ¬ Run (shadow P P twoTags (shifted P d)) 4 := by
  apply stopByPairs hp lo
  intro x y px py big
  have := lo x px
  have := lo y py
  unfold shifted
  by_cases h : P (x-2+2+d)
  · right
    intro k
    have := uniquePair hp h py k px (by omega)
    omega
  · exact Or.inl h

/-- Choose arbitrarily separated primary indices, keeping two prescribed
anchors below the third and all subsequent choices. -/
private theorem sequenceAbove (inf : UnboundedData P) (a b : ℕ) :
    ∃ z : ℕ → ℕ, (∀ i, b < z i ∧ P (z i)) ∧
      ∀ i j, i < j → 2 * (a + z i) < a + z j := by
  unfold UnboundedData at inf
  choose pick big mem using inf
  let bound : ℕ → ℕ := Nat.rec b (fun _ n => 2 * (a + pick n))
  let z (i : ℕ) := pick (bound i)
  have init : bound 0 = b := rfl
  have step (i : ℕ) : bound (i+1) = 2 * (a + z i) := rfl
  have high (i : ℕ) : bound i < z i := big (bound i)
  have mono : StrictMono bound := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [step]
    have := high i
    omega
  refine ⟨z, ?_, ?_⟩
  · intro i
    have := mono.monotone (Nat.zero_le i)
    have := high i
    exact ⟨by omega, mem _⟩
  · intro i j ij
    have := mono.monotone (show i+1 ≤ j by omega)
    have := step i
    have := high j
    omega

/-- Two primary anchors followed by an unbounded separated sequence
give every requested run length. -/
theorem minusRun (hp : B4 P) (inf : UnboundedData P) (r k : ℕ) :
    Run (shadow P P twoTags (minus P r)) k := by
  obtain ⟨a, ha, pa⟩ := inf (r+2)
  obtain ⟨b, hb, pb⟩ := inf a
  obtain ⟨z, high, gap⟩ := sequenceAbove inf a b
  have red {x y : ℕ} (px : P x) (py : P y) (ax : a ≤ x) (xy : x < y) :
      shadow P P twoTags (minus P r) (x+y) := by
    apply inShadow hp px py xy.ne
    rintro (small | outside)
    · omega
    · exact outside (by rwa [show x-2+2=x by omega])
  refine ⟨a+b, b-a, fun i => a+z i, red pa pb le_rfl hb, by omega, ?_, ?_, ?_⟩
  · intro i _
    obtain ⟨big, hz⟩ := high i
    change shadow P P twoTags (minus P r) (a + z i) ∧
      shadow P P twoTags (minus P r) (a + z i + (b-a))
    rw [show a + z i + (b-a) = b + z i by omega]
    exact ⟨red pa hz le_rfl (by omega), red pb hz hb.le big⟩
  · intro i j ij _
    exact gap i j ij
  · intro i j ij _ _
    obtain ⟨big, pi⟩ := high i
    have := gap i j ij
    exact ⟨z i + z j, red pi (high j).2 (by omega) (by omega), by dsimp; omega⟩

private theorem sequenceIn (inf : UnboundedData P) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ i, P (z i) := by
  obtain ⟨z, high, gap⟩ := sequenceAbove inf 0 0
  refine ⟨z, ?_, fun i => (high i).2⟩
  intro i j ij
  have := gap i j ij
  omega

/-- A B₄ set cannot contain three consecutive integers. -/
private theorem outsideAbove (hp : B4 P) (m : ℕ) :
    ∃ n, m < n ∧ ¬ P n := by
  by_cases a : P (m+1)
  · by_cases b : P (m+2)
    · refine ⟨m+3, by omega, ?_⟩
      intro c
      have := uniquePair hp a c b b (by omega)
      omega
    · exact ⟨m+2, by omega, b⟩
  · exact ⟨m+1, by omega, a⟩

private theorem shiftedLarge (hp : B4 P) (d : ℕ) : UnboundedData (shifted P d) := by
  intro m
  obtain ⟨n, big, off⟩ := outsideAbove hp (m+2+d)
  exact ⟨n-2-d, by omega, by unfold shifted; rwa [show n-2-d+2+d=n by omega]⟩

private theorem shiftedComplement (inf : UnboundedData P) (d : ℕ) :
    UnboundedData (fun v => ¬ shifted P d v) := by
  intro m
  obtain ⟨n, big, pn⟩ := inf (m+2+d)
  exact ⟨n-2-d, by omega, fun off => off (by rwa [show n-2-d+2+d=n by omega])⟩

private theorem minusLarge (hp : B4 P) (r : ℕ) : UnboundedData (minus P r) := by
  intro m
  obtain ⟨n, big, off⟩ := outsideAbove hp (m+2)
  exact ⟨n-2, by omega, Or.inr (by rwa [show n-2+2=n by omega])⟩

private theorem minusComplement (inf : UnboundedData P) (r : ℕ) :
    UnboundedData (fun v => ¬ minus P r v) := by
  intro m
  obtain ⟨n, big, pn⟩ := inf (m+2+r)
  refine ⟨n-2, by omega, ?_⟩
  rintro (small | off)
  · omega
  · exact off (by rwa [show n-2+2=n by omega])

private theorem injBasis {U : ℕ → ℕ → Prop}
    (inj : Function.Injective (fun i => shadow P P twoTags (U i))) :
    Function.Injective (fun i => basis P P twoTags (U i)) := by
  intro i j eq
  have same : U i = U j := basis_injective P P twoTags eq
  exact inj (congrArg (shadow P P twoTags) same)

/-- An infinite family with no run of length four. All primary data and both
tag indices are fixed. Varying the translation changes both the basis and
its shadow. Every selected column, its complement and the shadow are unbounded. -/
theorem positiveExamples (hp : B4 P) (lo : ∀ n, P n → 3 ≤ n)
    (inf : UnboundedData P) :
    ∃ U : ℕ → ℕ → Prop,
      Function.Injective (fun i => basis P P twoTags (U i)) ∧
      Function.Injective (fun i => shadow P P twoTags (U i)) ∧
      ∀ i, ¬ Run (shadow P P twoTags (U i)) 4 ∧
        UnboundedData (shadow P P twoTags (U i)) ∧
        UnboundedData (U i) ∧ UnboundedData (fun v => ¬ U i v) := by
  obtain ⟨z, mono, pz⟩ := sequenceIn inf
  let d (i : ℕ) := z (i+1) - z i
  let U (i : ℕ) := shifted P (d i)
  have step (i : ℕ) : 0 < d i ∧ z i + d i = z (i+1) := by
    have : z i < z (i+1) := mono (Nat.lt_succ_self i)
    dsimp [d]
    omega
  have miss (i : ℕ) : ¬ U i (z i-2) := by
    have := lo _ (pz i)
    have := step i
    intro ok
    apply ok
    rw [show z i-2+2+d i=z (i+1) by omega]
    exact pz _
  have active (i : ℕ) {x : ℕ} (px : P x) (ne : x ≠ z i) : U i (x-2) := by
    have := lo _ px
    have := step i
    intro hit
    have eq := uniquePair hp hit (pz i) px (pz (i+1)) (by omega)
    omega
  have inj : Function.Injective (fun i => shadow P P twoTags (U i)) := by
    intro i j eq
    change shadow P P twoTags (U i) = shadow P P twoTags (U j) at eq
    by_contra diff
    obtain ⟨y, big, py⟩ := inf (z i + z j)
    have inFirst := inShadow hp (pz i) py (by omega) (miss i)
    rw [eq] at inFirst
    exact outShadow lo (pz i) py (by omega)
      (active j (pz i) (fun e => diff (mono.injective e))) (active j py (by omega)) inFirst
  refine ⟨U, injBasis inj, inj, ?_⟩
  intro i
  exact ⟨shiftedStop hp lo (step i).1, largeShadow hp inf (pz i) (miss i),
    shiftedLarge hp (d i), shiftedComplement inf (d i)⟩

/-- An infinite family on the same primary data with runs of every length.
Increasing the threshold removes a previously visible pair sum. -/
theorem negativeExamples (hp : B4 P) (lo : ∀ n, P n → 3 ≤ n)
    (inf : UnboundedData P) :
    ∃ U : ℕ → ℕ → Prop,
      Function.Injective (fun i => basis P P twoTags (U i)) ∧
      Function.Injective (fun i => shadow P P twoTags (U i)) ∧
      ∀ i, (∀ k, Run (shadow P P twoTags (U i)) k) ∧
        UnboundedData (shadow P P twoTags (U i)) ∧
        UnboundedData (U i) ∧ UnboundedData (fun v => ¬ U i v) := by
  obtain ⟨z, mono, pz⟩ := sequenceIn inf
  let U (i : ℕ) := minus P (z (i+1))
  have miss (i : ℕ) : ¬ U i (z (i+1)-2) := by
    have := lo _ (pz (i+1))
    rintro (small | outside)
    · omega
    · exact outside (by rw [show z (i+1)-2+2=z (i+1) by omega]; exact pz _)
  have active {i j : ℕ} (lt : i < j+1) : U j (z i-2) := by
    have := mono lt
    have := lo _ (pz i)
    exact Or.inl (by omega)
  have diff {i j : ℕ} (lt : i < j) :
      shadow P P twoTags (U i) ≠ shadow P P twoTags (U j) := by
    intro eq
    have ne := (mono (Nat.zero_lt_succ i)).ne'
    have inFirst := inShadow hp (pz (i+1)) (pz 0) ne (miss i)
    rw [eq] at inFirst
    exact outShadow lo (pz (i+1)) (pz 0) ne
      (active (show i+1 < j+1 by omega)) (active (Nat.zero_lt_succ j)) inFirst
  have inj : Function.Injective (fun i => shadow P P twoTags (U i)) := by
    intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (diff lt eq).elim
    · exact same
    · exact (diff gt eq.symm).elim
  refine ⟨U, injBasis inj, inj, ?_⟩
  intro i
  exact ⟨minusRun hp inf (z (i+1)), largeShadow hp inf (pz (i+1)) (miss i),
    minusLarge hp (z (i+1)), minusComplement inf (z (i+1))⟩

/-- Within (r,2r] a mask F can turn off arbitrary slots independently.
Outside that block the translated primary predicate is unchanged. -/
def masked (P F : ℕ → Prop) (r d v : ℕ) : Prop :=
  shifted P d v ∧ (plus r v ∨ ¬ F (v+2))

private theorem maskedAway (hp : B4 P) (lo : ∀ n, P n → 3 ≤ n)
    {r d x : ℕ} (pr : P r) (hd : 0 < d) (pd : P (r+d))
    (F : ℕ → Prop) (px : P x) (away : x < r ∨ 2*r < x) :
    masked P F r d (x-2) := by
  have := lo x px
  refine ⟨?_, Or.inl (by unfold plus; omega)⟩
  intro hit
  have := uniquePair hp hit pr px pd (by omega)
  omega

/-- This bound uses only the separated-pair test. No values of F are
needed to rule out the run. -/
theorem maskedStop (hp : B4 P) (lo : ∀ n, P n → 3 ≤ n)
    {r d : ℕ} (pr : P r) (hd : 0 < d) (pd : P (r+d)) (F : ℕ → Prop) :
    ¬ Run (shadow P P twoTags (masked P F r d)) 4 := by
  apply stopByPairs hp lo
  intro x y px py gap
  by_cases small : x < r
  · exact Or.inl (maskedAway hp lo pr hd pd F px (Or.inl small))
  · exact Or.inr (maskedAway hp lo pr hd pd F py (Or.inr (by omega)))

/-- The mask can be read from a slot or from pair sums against every
larger primary element above 2r. The shadow remains unbounded even
when the mask is empty. -/
theorem maskedExamples (hp : B4 P) (lo : ∀ n, P n → 3 ≤ n)
    (inf : UnboundedData P) {r d : ℕ} (pr : P r) (hd : 0 < d)
    (pd : P (r+d)) (F : ℕ → Prop) :
    ¬ Run (shadow P P twoTags (masked P F r d)) 4 ∧
    UnboundedData (shadow P P twoTags (masked P F r d)) ∧
    UnboundedData (masked P F r d) ∧
    UnboundedData (fun v => ¬ masked P F r d v) ∧
    ∀ x, P x → r < x → x ≤ 2*r →
      (masked P F r d (x-2) ↔ ¬ F x) ∧
      ∀ y, P y → 2*r < y → (shadow P P twoTags (masked P F r d) (x+y) ↔ F x) := by
  refine ⟨maskedStop hp lo pr hd pd F, ?_, ?_, ?_, ?_⟩
  · apply largeShadow hp inf pr
    intro ok
    have := lo r pr
    exact ok.1 (by rwa [show r-2+2+d=r+d by omega])
  · intro m
    obtain ⟨v, big, hv⟩ := shiftedLarge hp d (m+2*r)
    exact ⟨v, by omega, hv, Or.inl (Or.inr (by omega))⟩
  · intro m
    obtain ⟨v, big, hv⟩ := shiftedComplement inf d m
    exact ⟨v, big, fun ok => hv ok.1⟩
  · intro x px low high
    have := lo x px
    have read : masked P F r d (x-2) ↔ ¬ F x := by
      constructor
      · rintro ⟨_, away | off⟩
        · unfold plus at away
          omega
        · rwa [show x-2+2=x by omega] at off
      · intro off
        refine ⟨?_, Or.inr (by rwa [show x-2+2=x by omega])⟩
        intro hit
        have := uniquePair hp hit pr px pd (by omega)
        omega
    refine ⟨read, ?_⟩
    intro y py big
    constructor
    · intro red
      by_contra off
      exact outShadow lo px py (by omega) (read.mpr off)
        (maskedAway hp lo pr hd pd F py (Or.inr big)) red
    · exact fun on => inShadow hp px py (by omega) (fun ok => read.mp ok on)

end Erdos338.Four.Pair
