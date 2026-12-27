import BinaryFour

/-!
The four-summand branch can be recognized by reading just the value set.
All order statements below are unconditional within the binary family.
-/
namespace Erdos338.Binary
set_option autoImplicit false

variable {a b c t u x n : ℤ} {V : Set ℕ} {m r H : ℕ}

/-- The residue observation uses only set membership up to the cutoff. -/
def ResiduesEight (V : Set ℕ) (H : ℕ) : Prop :=
  ∃ u : ℕ, Odd u ∧ ∀ n ∈ V, n ≤ H → n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = u % 8

private def allows (u n : ℤ) : Prop :=
  n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = u % 8

private theorem squares (x : ℤ) :
    (x % 4 = 0 ∧ x^2 % 8 = 0) ∨ (x % 4 = 2 ∧ x^2 % 8 = 4) ∨
    (x % 2 = 1 ∧ x^2 % 8 = 1) := by
  have h : x^2 = (x%4)^2 + 8*((x%4)*(x/4)+2*(x/4)^2) := by
    calc
      x^2 = (x%4+4*(x/4))^2 := congrArg (fun y : ℤ => y^2) (Int.emod_add_mul_ediv x 4).symm
      _ = _ := by ring
  rw [h,Int.add_mul_emod_self_left]
  have hr : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases hr with h|h|h|h <;> rw [h] <;> omega

private theorem odd_square (ha : a % 2 = 1) : a^2 ≡ 1 [ZMOD 8] := by
  have h := squares a
  change a^2 % 8 = 1
  omega

private theorem scale (ha : a % 2 = 1) (h : allows u n) : allows (a*u) (a*n) := by
  rcases h with hz|hf|hu
  · left
    have e : n ≡ 0 [ZMOD 8] := hz
    simpa [Int.ModEq] using e.mul_left a
  · right
    left
    have e : n ≡ 4 [ZMOD 8] := hf
    have ee : (a*n)%8 = (a*4)%8 := e.mul_left a
    omega
  · exact Or.inr (Or.inr (Int.ModEq.mul_left a hu))

private theorem normalize (ha : a % 2 = 1) (h : allows a n) : allows 1 (a*n) := by
  have e := scale ha h
  have k : (a*a)%8 = 1 := by rw [← sq]; exact odd_square ha
  unfold allows at *
  omega

private theorem unscale (ha : a % 2 = 1) (h : allows 1 (a*n)) : allows a n := by
  have e := scale ha h
  have k : (a*(a*n))%8 = n%8 := by
    rw [← mul_assoc,← sq]
    simpa [Int.ModEq] using (odd_square ha).mul_right n
  unfold allows at *
  rw [k,mul_one] at e
  exact e

/-- After multiplying the four probes by an odd leading coefficient,
    only the square classes 0,1,4 are allowed. -/
private theorem four_bits (s v : ℤ) (hs : allows 1 s)
    (hp : allows 1 (1+s+2*v)) (hm : allows 1 (1+s-2*v)) :
    s ≡ v^2 [ZMOD 8] := by
  have hv := squares v
  change s % 8 = v^2 % 8
  unfold allows at hs hp hm
  omega

private theorem normalize_sum (ha : a % 2 = 1) (z : ℤ)
    (h : allows a (a+c+2*z)) : allows 1 (1+a*c+2*(a*z)) := by
  have e := normalize ha h
  rw [show a*(a+c+2*z)=a^2+(a*c+2*(a*z)) by ring] at e
  have k : (a^2+(a*c+2*(a*z)))%8 = (1+(a*c+2*(a*z)))%8 :=
    (odd_square ha).add (Int.ModEq.refl _)
  unfold allows at *
  rw [k, ← add_assoc] at e
  exact e

private theorem odd_side (ha : a % 2 = 1) (hu : u % 2 = 1)
    (ha' : allows u a) (hc : allows u c)
    (hp : allows u (a+c+2*t)) (hm : allows u (a+c-2*t)) : 8 ∣ a*c-t^2 := by
  have eq : a%8 = u%8 := by unfold allows at ha'; omega
  have replace_u : ∀ n, allows u n → allows a n := by
    intro n h
    unfold allows
    rw [eq]
    exact h
  have p := normalize_sum ha t (replace_u _ hp)
  have m := normalize_sum ha (-t) (c := c) (by
    rw [show a+c+2*(-t) = a+c-2*t by ring]
    exact replace_u _ hm)
  rw [show 1+a*c+2*(a*(-t)) = 1+a*c-2*(a*t) by ring] at m
  have e := four_bits (a*c) (a*t) (normalize ha (replace_u _ hc)) p m
  rw [mul_pow] at e
  have q : a^2*t^2 ≡ t^2 [ZMOD 8] := by simpa using (odd_square ha).mul_right (t^2)
  exact Int.modEq_iff_dvd.mp (e.trans q).symm

private theorem odd_coefficient (p : Primitive a (2*t) c) : a%2 = 1 ∨ c%2 = 1 := by
  by_contra h
  have e := p 2 (by decide) (by omega) (by omega) (by omega)
  omega

private theorem from_probes (p : Primitive a b c) (hu : u % 2 = 1)
    (ha : allows u a) (hc : allows u c)
    (hp : allows u (a+c+b)) (hm : allows u (a+c-b)) : 32 ∣ 4*a*c-b^2 := by
  obtain ⟨t,rfl⟩ : 2 ∣ b := by
    unfold allows at hp hm
    omega
  have h : 8 ∣ a*c-t^2 := by
    rcases odd_coefficient p with o|o
    · exact odd_side o hu ha hc hp hm
    · rw [mul_comm a c]
      rw [add_comm a c] at hp hm
      exact odd_side o hu hc ha hp hm
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by linear_combination 4*hk⟩

private theorem to_residue (ha : a % 2 = 1) (hd : 8 ∣ a*c-t^2) (x y : ℤ) :
    allows a (value a (2*t) c x y) := by
  obtain ⟨k,hk⟩ := hd
  apply unscale ha
  have e : a * value a (2*t) c x y = (a*x+t*y)^2+8*(k*y^2) := by
    unfold value
    linear_combination y^2*hk
  unfold allows
  rw [e,Int.add_mul_emod_self_left]
  have h := squares (a*x+t*y)
  omega

/-- This direction holds for every cutoff. -/
theorem residuesEight_of_disc (p : Primitive a b c)
    (hd : 32 ∣ 4*a*c-b^2) (H : ℕ) : ResiduesEight (values a b c) H := by
  obtain ⟨t,rfl⟩ : 2 ∣ b := by
    have := squares b
    rw [show 4*a*c = 4*(a*c) by ring] at hd
    omega
  have h : 8 ∣ a*c-t^2 := by
    rw [show 4*a*c-(2*t)^2 = 4*(a*c-t^2) by ring] at hd
    omega
  rcases odd_coefficient p with o|o
  · refine ⟨(a%8).toNat,Nat.odd_iff.mpr (by omega),?_⟩
    rintro n ⟨_,x,y,e⟩ _
    have w := to_residue o h x y
    rw [e] at w
    unfold allows at w
    omega
  · refine ⟨(c%8).toNat,Nat.odd_iff.mpr (by omega),?_⟩
    rintro n ⟨_,x,y,e⟩ _
    rw [mul_comm a c] at h
    have w := to_residue o h y x
    rw [show value c (2*t) a y x = value a (2*t) c x y by unfold value; ring, e] at w
    unfold allows at w
    omega

/-- The four diagnostic values are f(1,0), f(0,1), f(1,1) and f(1,-1). -/
private theorem disc_probes (pos : Positive a b c) (p : Primitive a b c)
    (cut : a+c+b ≤ (H : ℤ)) (cut' : a+c-b ≤ (H : ℤ)) :
    ResiduesEight (values a b c) H → 32 ∣ 4*a*c-b^2 := by
  rintro ⟨u,hu,w⟩
  have probe : ∀ z x y : ℤ, value a b c x y = z → 0 < z → z ≤ (H : ℤ) → allows u z := by
    intro z x y eq pos hz
    have e := w z.toNat ⟨by omega,x,y,eq.trans (Int.toNat_of_nonneg pos.le).symm⟩ (by omega)
    unfold allows
    omega
  obtain ⟨ha,disc⟩ := pos
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have big : b^2 < (a+c)^2 := by nlinarith [sq_nonneg (a-c)]
  have plus : 0 < a+c+b := by nlinarith
  have minus : 0 < a+c-b := by nlinarith
  apply from_probes p (u := u) (by have := Nat.odd_iff.mp hu; omega)
  · exact probe a 1 0 (by simp [value]) (by omega) (by omega)
  · exact probe c 0 1 (by simp [value]) (by omega) (by omega)
  · exact probe _ 1 1 (by unfold value; ring) plus cut
  · exact probe _ 1 (-1) (by unfold value; ring) minus cut'

private theorem pos_reduced (d : Reduced a b c) : Positive a b c := by
  obtain ⟨ha,hb,hba,hac⟩ := d
  exact ⟨ha,by nlinarith⟩

theorem residuesEight_cutoff (d : Reduced a b c) (p : Primitive a b c)
    (cut : a+c+b ≤ (H : ℤ)) :
    ResiduesEight (values a b c) H ↔ 32 ∣ 4*a*c-b^2 :=
  ⟨disc_probes (pos_reduced d) p cut (by have := d.2.1; omega),
    fun h => residuesEight_of_disc p h H⟩

private theorem escape_height (d : Reduced a b c) (h : r ∈ values a b c)
    (out : ∀ x : ℤ, (r : ℤ) ≠ a*x^2) : c ≤ r := by
  obtain ⟨_,x,y,e⟩ := h
  by_cases z : y = 0
  · subst y
    exact (out x (by simpa [value] using e.symm)).elim
  exact (height d x z).trans e.le

/-- The witness r need not be the first such value. -/
theorem residuesEight_iff (d : Reduced a b c) (p : Primitive a b c)
    (h : r ∈ values a b c) (out : ∀ x : ℤ, (r : ℤ) ≠ a*x^2) :
    ResiduesEight (values a b c) (3*r) ↔ 32 ∣ 4*a*c-b^2 := by
  have := escape_height d h out
  apply residuesEight_cutoff d p
  obtain ⟨_,_,_,_⟩ := d
  omega

/-- Even when c belongs to the ray, a+c+b lies strictly between
    successive multiples of integer squares. -/
private theorem escape (d : Reduced a b c) :
    ∃ r ∈ values a b c, (r : ℤ) ≤ a+c+b ∧ ∀ x : ℤ, (r : ℤ) ≠ a*x^2 := by
  obtain ⟨ha,hb,hba,hac⟩ := d
  have hc : 0 < c := by omega
  by_cases outside : ∀ x : ℤ, c ≠ a*x^2
  · exact ⟨c.toNat,⟨by omega,0,1,by simpa [value] using (Int.toNat_of_nonneg hc.le).symm⟩,
      by omega,by rwa [Int.toNat_of_nonneg hc.le]⟩
  obtain ⟨x,hx⟩ := not_forall.mp outside
  let k := (x.natAbs : ℤ)
  have e : c = a*k^2 := by rw [show k^2 = x^2 from Int.natAbs_sq x]; exact not_not.mp hx
  have hk : 1 ≤ k := by
    have hn : 0 ≤ k := by exact Int.natCast_nonneg _
    by_contra h
    rw [show k = 0 by omega] at e
    simp at e
    omega
  have upper : a+c+b < a*(k+1)^2 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hk)]
  have he : 0 < a+c+b := by omega
  refine ⟨(a+c+b).toNat,⟨by omega,1,1,?_⟩,by omega,?_⟩
  · rw [Int.toNat_of_nonneg he.le]
    unfold value
    ring
  rw [Int.toNat_of_nonneg he.le]
  intro y hy
  have disj : y^2 ≤ k^2 ∨ (k+1)^2 ≤ y^2 := by
    rcases (show y ≤ -(k+1) ∨ (-k ≤ y ∧ y ≤ k) ∨ k+1 ≤ y by omega) with l|⟨l,r⟩|r
    · right
      nlinarith
    · left
      nlinarith
    · right
      nlinarith
  rcases disj with h|h
  · have := mul_le_mul_of_nonneg_left h ha.le
    omega
  · have := mul_le_mul_of_nonneg_left h ha.le
    omega

/-- The least mark and the first mark outside its square multiples. -/
def FirstFour (V : Set ℕ) (m r : ℕ) : Prop :=
  IsLeast V m ∧ IsLeast {z | z ∈ V ∧ ∀ x : ℤ, (z : ℤ) ≠ (m : ℤ)*x^2} r

private theorem least_reduced (d : Reduced a b c) : IsLeast (values a b c) a.toNat := by
  have ha := d.1
  refine ⟨⟨by omega,1,0,?_⟩,?_⟩
  · simpa [value] using (Int.toNat_of_nonneg ha.le).symm
  · intro n hn
    have := first_bound d hn
    omega

/-- Both searches terminate, and the second mark is already visible at
    a+c+b in any reduced presentation. -/
theorem firstFour_reduced (d : Reduced a b c) :
    ∃ r, FirstFour (values a b c) a.toNat r ∧ (r : ℤ) ≤ a+c+b := by
  classical
  let Q : ℕ → Prop := fun z => z ∈ values a b c ∧ ∀ x : ℤ, (z : ℤ) ≠ a*x^2
  obtain ⟨r,h,lim,out⟩ := escape d
  have ex : ∃ z, Q z := ⟨r,h,out⟩
  have l : IsLeast {z | Q z} (Nat.find ex) :=
    ⟨Nat.find_spec ex, fun _ hz => Nat.find_min' ex hz⟩
  have le : Nat.find ex ≤ r := l.2 (show Q r from ⟨h,out⟩)
  refine ⟨Nat.find ex,⟨least_reduced d,?_⟩,by omega⟩
  rw [Int.toNat_of_nonneg d.1.le]
  exact l

theorem firstFour_exists (f : Family V) : ∃ m r, FirstFour V m r := by
  obtain ⟨a,b,c,d,_,rfl⟩ := reduced_rep f
  obtain ⟨r,h,_⟩ := firstFour_reduced d
  exact ⟨a.toNat,r,h⟩

theorem FirstFour.unique {m' r' : ℕ} (h : FirstFour V m r) (g : FirstFour V m' r') :
    m = m' ∧ r = r' := by
  obtain rfl := h.1.unique g.1
  exact ⟨rfl,h.2.unique g.2⟩

/-- No form, discriminant or order information enters the test. -/
def TestFour (V : Set ℕ) : Prop :=
  ∃ m r, FirstFour V m r ∧ ResiduesEight V (3*r)

theorem testFour_iff_read (obs : FirstFour V m r) :
    TestFour V ↔ ResiduesEight V (3*r) := by
  refine ⟨?_,fun h => ⟨m,r,obs,h⟩⟩
  rintro ⟨m',r',g,h⟩
  obtain ⟨rfl,rfl⟩ := obs.unique g
  exact h

private theorem FirstFour.reduced (obs : FirstFour (values a b c) m r)
    (d : Reduced a b c) :
    (m : ℤ) = a ∧ r ∈ values a b c ∧ ∀ x : ℤ, (r : ℤ) ≠ a*x^2 := by
  have he : (m : ℤ) = a := by
    rw [obs.1.unique (least_reduced d), Int.toNat_of_nonneg d.1.le]
  have h : r ∈ values a b c ∧ ∀ x : ℤ, (r : ℤ) ≠ (m : ℤ)*x^2 := obs.2.1
  rw [he] at h
  exact ⟨he,h⟩

/-- All future residue observations are determined by the first one. -/
theorem testFour_iff_all (f : Family V) : TestFour V ↔ ∀ H, ResiduesEight V H := by
  refine ⟨?_,fun h => ?_⟩
  · obtain ⟨a,b,c,d,p,rfl⟩ := reduced_rep f
    rintro ⟨m,r,obs,pass⟩
    obtain ⟨_,h,out⟩ := obs.reduced d
    exact residuesEight_of_disc p ((residuesEight_iff d p h out).mp pass)
  · obtain ⟨m,r,obs⟩ := firstFour_exists f
    exact ⟨m,r,obs,h _⟩

/-- This equivalence applies even to presentations that are not reduced. -/
theorem testFour_iff_disc (pos : Positive a b c) (p : Primitive a b c) :
    TestFour (values a b c) ↔ 32 ∣ 4*a*c-b^2 := by
  rw [testFour_iff_all ⟨a,b,c,pos,p,rfl⟩]
  refine ⟨?_,residuesEight_of_disc p⟩
  intro h
  let cutoff := (a+c+b).toNat + (a+c-b).toNat
  exact disc_probes pos p (by dsimp [cutoff]; omega) (by dsimp [cutoff]; omega) (h cutoff)

/-- Divisibility by 32 depends only on the represented positive integers. -/
theorem disc_four_invariant {A B C : ℤ} (pos : Positive a b c) (p : Primitive a b c)
    (pos' : Positive A B C) (p' : Primitive A B C) (e : values a b c = values A B C) :
    32 ∣ 4*a*c-b^2 ↔ 32 ∣ 4*A*C-B^2 := by
  rw [← testFour_iff_disc pos p, e, testFour_iff_disc pos' p']

/-- The slightly shorter cutoff 2m+r works even with an arbitrary escape r. -/
theorem testFour_iff_cutoff (f : Family V) (least : IsLeast V m) (h : r ∈ V)
    (out : ∀ x : ℤ, (r : ℤ) ≠ (m : ℤ)*x^2) (cut : 2*m+r ≤ H) :
    TestFour V ↔ ResiduesEight V H := by
  obtain ⟨a,b,c,d,p,rfl⟩ := reduced_rep f
  have he : (m : ℤ) = a := by
    rw [least.unique (least_reduced d),Int.toNat_of_nonneg d.1.le]
  rw [he] at out
  have := escape_height d h out
  rw [testFour_iff_disc (pos_reduced d) p, residuesEight_cutoff d p]
  have := d.2.2.1
  omega

/-- The final conclusion is unconditional and set-only. -/
theorem testFour_orders (f : Family V) (pass : TestFour V) :
    (basisOrder V, restrictedOrder V) = (4,4) := by
  obtain ⟨a,b,c,pos,p,rfl⟩ := f
  exact orders_four pos p ((testFour_iff_disc pos p).mp pass)

/-- In particular, the first witness with a passing 3r cutoff suffices. -/
theorem residuesEight_orders (f : Family V) (obs : FirstFour V m r)
    (pass : ResiduesEight V (3*r)) : (basisOrder V, restrictedOrder V) = (4,4) :=
  testFour_orders f ((testFour_iff_read obs).mpr pass)

/-- A directly executable test of the list of observed marks. -/
def readFour (l : List ℕ) : Bool :=
  ([1,3,5,7] : List ℕ).any fun u =>
    l.all fun n => decide (n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = u)

theorem readFour_iff (V : Set ℕ) (H : ℕ) :
    readFour (initial V H) = true ↔ ResiduesEight V H := by
  simp only [readFour, List.any_eq_true, List.all_eq_true, decide_eq_true_iff, mem_initial]
  constructor
  · rintro ⟨u,hu,h⟩
    have small : u%2 = 1 ∧ u < 8 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl <;> decide
    refine ⟨u,Nat.odd_iff.mpr small.1,?_⟩
    intro n hn le
    rw [Nat.mod_eq_of_lt small.2]
    exact h n ⟨le,hn⟩
  · rintro ⟨u,hu,h⟩
    refine ⟨u%8,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil]
      have := Nat.odd_iff.mp hu
      omega
    · rintro n ⟨le,hn⟩
      exact h n hn le

/-- V and its finite list of observations have the same two first marks
    whenever the second one is visible. -/
theorem firstFour_iff_initial (cut : r ≤ H) :
    FirstFour {n | n ∈ initial V H} m r ↔ FirstFour V m r := by
  have eq : ∀ n : ℕ, n ∈ {n | n ∈ initial V H} ↔ n ≤ H ∧ n ∈ V :=
    fun _ => mem_initial
  constructor
  · rintro ⟨⟨ma,mleast⟩,⟨⟨ra,out⟩,rleast⟩⟩
    have le := ((eq m).mp ma).1
    refine ⟨⟨((eq m).mp ma).2,?_⟩,⟨⟨((eq r).mp ra).2,out⟩,?_⟩⟩
    · intro n hn
      by_cases h : n ≤ H
      · exact mleast ((eq n).mpr ⟨h,hn⟩)
      omega
    · rintro n ⟨hn,no⟩
      by_cases h : n ≤ H
      · exact rleast (show n ∈ _ from ⟨(eq n).mpr ⟨h,hn⟩,no⟩)
      omega
  · rintro ⟨⟨ma,mleast⟩,⟨⟨ra,out⟩,rleast⟩⟩
    have le := mleast ra
    refine ⟨⟨(eq m).mpr ⟨le.trans cut,ma⟩,?_⟩,⟨⟨(eq r).mpr ⟨cut,ra⟩,out⟩,?_⟩⟩
    · exact fun n hn => mleast ((eq n).mp hn).2
    · exact fun n hn => rleast (show n ∈ _ from ⟨((eq n).mp hn.1).2,hn.2⟩)

/-- The hypotheses beyond Family can all be read off the same finite list. -/
theorem orders_four_initial (f : Family V) (cut : 2*m+r ≤ H)
    (obs : FirstFour {n | n ∈ initial V H} m r)
    (pass : readFour (initial V H) = true) :
    (basisOrder V, restrictedOrder V) = (4,4) := by
  have h := (firstFour_iff_initial (by omega : r ≤ H)).mp obs
  apply testFour_orders f
  apply (testFour_iff_cutoff f h.1 h.2.1.1 h.2.1.2 cut).mpr
  exact (readFour_iff V H).mp pass


end Erdos338.Binary
