import BinaryTenBLift

/-! Signed permutations of the three equivalent positions. -/
namespace Erdos338.Binary.TenB
set_option autoImplicit false
variable {n m : ℤ} {x v : V}

def Miss (n : ℤ) (x : V) := Bad n ∧ Ad n x ∧ Prim x ∧ 19 < n

theorem Near.map (s : V → V) (lin : ∀ a X b Y, s (mix a X b Y) = mix a (s X) b (s Y))
    (h : Near m x v) : Near m (s x) (s v) := by
  obtain ⟨l,E,rfl⟩ := h
  exact ⟨l,s E,lin ..⟩

private theorem fixed_map (s : V → V) (inv : ∀ X, s (s X) = X)
    (lin : ∀ a X b Y, s (mix a X b Y) = mix a (s X) b (s Y))
    (ad : ∀ X, Ad n X → Ad n (s X)) (old : Fixed n m v) : Fixed n m (s v) := by
  intro X h a b
  have ha := a.map s lin
  have hb := b.map s lin
  rw [inv] at ha hb
  have he := (old (ad X h) ha hb).map s lin
  rwa [inv] at he

def na (x : V) : V := ⟨-x.a,x.b,x.c,x.d⟩
private theorem ad_na (x : V) (ad : Ad n x) : Ad n (TenB.na x) := by
  obtain ⟨e,p,q⟩ := ad
  refine ⟨?_,?_⟩
  · rw [← e]
    simp only [TenB.na,dot]
    ring
  · simp only [TenB.na]
    omega
theorem Miss.na (h : Miss n x) : Miss n (TenB.na x) := by
  refine ⟨h.1,ad_na x h.2.1,?_,h.2.2.2⟩
  intro t a b c d
  simp only [TenB.na] at a b c d
  exact h.2.2.1 t (by simpa using a) b c d
theorem Fixed.na (h : Fixed n m v) : Fixed n m (TenB.na v) := by
  exact fixed_map TenB.na (by intro X; simp only [TenB.na,neg_neg])
    (by intro a X b Y; simp only [TenB.na,mix,V.mk.injEq,and_true]; ring) ad_na h

def nb (x : V) : V := ⟨x.a,-x.b,x.c,x.d⟩
private theorem ad_nb (x : V) (ad : Ad n x) : Ad n (TenB.nb x) := by
  obtain ⟨e,p,q⟩ := ad
  refine ⟨?_,?_⟩
  · rw [← e]
    simp only [TenB.nb,dot]
    ring
  · simp only [TenB.nb]
    omega
theorem Miss.nb (h : Miss n x) : Miss n (TenB.nb x) := by
  refine ⟨h.1,ad_nb x h.2.1,?_,h.2.2.2⟩
  intro t a b c d
  simp only [TenB.nb] at a b c d
  exact h.2.2.1 t a (by simpa using b) c d
theorem Fixed.nb (h : Fixed n m v) : Fixed n m (TenB.nb v) := by
  exact fixed_map TenB.nb (by intro X; simp only [TenB.nb,neg_neg])
    (by intro a X b Y; simp only [TenB.nb,mix,V.mk.injEq,and_true,true_and]; ring) ad_nb h

def nc (x : V) : V := ⟨x.a,x.b,-x.c,x.d⟩
private theorem ad_nc (x : V) (ad : Ad n x) : Ad n (TenB.nc x) := by
  obtain ⟨e,p,q⟩ := ad
  refine ⟨?_,?_⟩
  · rw [← e]
    simp only [TenB.nc,dot]
    ring
  · simp only [TenB.nc]
    omega
theorem Miss.nc (h : Miss n x) : Miss n (TenB.nc x) := by
  refine ⟨h.1,ad_nc x h.2.1,?_,h.2.2.2⟩
  intro t a b c d
  simp only [TenB.nc] at a b c d
  exact h.2.2.1 t a b (by simpa using c) d
theorem Fixed.nc (h : Fixed n m v) : Fixed n m (TenB.nc v) := by
  exact fixed_map TenB.nc (by intro X; simp only [TenB.nc,neg_neg])
    (by intro a X b Y; simp only [TenB.nc,mix,V.mk.injEq,and_true,true_and]; ring) ad_nc h

def nd (x : V) : V := ⟨x.a,x.b,x.c,-x.d⟩
private theorem ad_nd (x : V) (ad : Ad n x) : Ad n (TenB.nd x) := by
  obtain ⟨e,p,q⟩ := ad
  refine ⟨?_,?_⟩
  · rw [← e]
    simp only [TenB.nd,dot]
    ring
  · simp only [TenB.nd]
    omega
theorem Miss.nd (h : Miss n x) : Miss n (TenB.nd x) := by
  refine ⟨h.1,ad_nd x h.2.1,?_,h.2.2.2⟩
  intro t a b c d
  simp only [TenB.nd] at a b c d
  exact h.2.2.1 t a b c (by simpa using d)
theorem Fixed.nd (h : Fixed n m v) : Fixed n m (TenB.nd v) := by
  exact fixed_map TenB.nd (by intro X; simp only [TenB.nd,neg_neg])
    (by intro a X b Y; simp only [TenB.nd,mix,V.mk.injEq,true_and]; ring) ad_nd h

def bc (x : V) : V := ⟨x.a,x.c,x.b,x.d⟩
private theorem ad_bc (x : V) (ad : Ad n x) : Ad n (TenB.bc x) := by
  obtain ⟨e,p,q⟩ := ad
  refine ⟨?_,?_⟩
  · rw [← e]
    simp only [TenB.bc,dot]
    ring
  · simp only [TenB.bc]
    omega
theorem Miss.bc (h : Miss n x) : Miss n (TenB.bc x) := by
  refine ⟨h.1,ad_bc x h.2.1,?_,h.2.2.2⟩
  intro t a b c d
  simp only [TenB.bc] at a b c d
  exact h.2.2.1 t a c b d
theorem Fixed.bc (h : Fixed n m v) : Fixed n m (TenB.bc v) := by
  exact fixed_map TenB.bc (fun _ => rfl)
    (fun _ _ _ _ => rfl) ad_bc h

def cd (x : V) : V := ⟨x.a,x.b,x.d,x.c⟩
private theorem ad_cd (x : V) (ad : Ad n x) : Ad n (TenB.cd x) := by
  obtain ⟨e,p,q⟩ := ad
  refine ⟨?_,?_⟩
  · rw [← e]
    simp only [TenB.cd,dot]
    ring
  · simp only [TenB.cd]
    omega
theorem Miss.cd (h : Miss n x) : Miss n (TenB.cd x) := by
  refine ⟨h.1,ad_cd x h.2.1,?_,h.2.2.2⟩
  intro t a b c d
  simp only [TenB.cd] at a b c d
  exact h.2.2.1 t a b d c
theorem Fixed.cd (h : Fixed n m v) : Fixed n m (TenB.cd v) := by
  exact fixed_map TenB.cd (fun _ => rfl)
    (fun _ _ _ _ => rfl) ad_cd h

def bd (x : V) : V := ⟨x.a,x.d,x.c,x.b⟩
private theorem ad_bd (x : V) (ad : Ad n x) : Ad n (TenB.bd x) := by
  obtain ⟨e,p,q⟩ := ad
  refine ⟨?_,?_⟩
  · rw [← e]
    simp only [TenB.bd,dot]
    ring
  · simp only [TenB.bd]
    omega
theorem Miss.bd (h : Miss n x) : Miss n (TenB.bd x) := by
  refine ⟨h.1,ad_bd x h.2.1,?_,h.2.2.2⟩
  intro t a b c d
  simp only [TenB.bd] at a b c d
  exact h.2.2.1 t a d c b
theorem Fixed.bd (h : Fixed n m v) : Fixed n m (TenB.bd v) := by
  exact fixed_map TenB.bd (fun _ => rfl)
    (fun _ _ _ _ => rfl) ad_bd h

end Erdos338.Binary.TenB
