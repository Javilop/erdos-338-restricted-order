import BinarySeparate

/-! Work in the first three coordinates. The fourth stays zero.
    The same cleared rotations work for every initial vector in
    the chosen residue class. They act as the identity modulo two. -/
namespace Erdos338.Binary.Sphere
set_option autoImplicit false
variable {m : ℕ}

private lemma choose_parity (odd : ((m : ℤ) : ZMod 2) = 1)
    (r : ZMod m) (b : ℤ) : ∃ t : ℤ, (t : ZMod m) = r ∧ (t : ZMod 2) = b := by
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective r
  have zero : ((m : ℤ) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_refl _)
  refine ⟨(1-m)*a+m*b, ?_, ?_⟩
  · rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_one, zero, ha]
    ring
  · rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_one, odd]
    ring

private lemma normal (odd : ((m : ℤ) : ZMod 2) = 1)
    (u : Vec (ZMod m)) (hu : u 3 = 0) :
    ∃ z : Vec ℤ, red m z = u ∧ z 3 = 0 ∧ ((q z : ℤ) : ZMod 2) = 1 := by
  choose t ht he using fun i => choose_parity odd (u i) (axis 0 i)
  let z : Vec ℤ := fun i => if i = 3 then 0 else t i
  have x : red 2 z = axis 0 := by
    funext i
    by_cases h : i = 3
    · subst i; norm_num [red,z,axis]
    · simp [red,z,h,he,axis]
  refine ⟨z, ?_, by simp [z], by rw [cast_q, x, axis_q]⟩
  funext i
  by_cases h : i = 3
  · subst i; simp [red,z,hu]
  · simp [red,z,h,ht]

private def Transport (u : Vec (ZMod m)) : Prop :=
  ∃ s : ℤ, (s : ZMod m) = 1 ∧ (s : ZMod 2) = 1 ∧
  ∀ w : Vec ℤ, red m w = axis 0 → w 3 = 0 →
    ∃ x : Vec ℤ, q x = s^2*q w ∧ red m x = u ∧ x 3 = 0 ∧ red 2 x = red 2 w

private lemma reflect3 (odd : ((m : ℤ) : ZMod 2) = 1)
    {u v : Vec (ZMod m)} (hu : q u = 1) (hv : q v = 1)
    (u3 : u 3 = 0) (v3 : v 3 = 0) (good : IsUnit (q (u+v)))
    (base : Transport u) : Transport v := by
  obtain ⟨s,hs,hs2,trans⟩ := base
  obtain ⟨b,hb⟩ := good.exists_left_inv
  obtain ⟨k,hk,hk2⟩ := choose_parity odd b 1
  obtain ⟨z,hz,hz3,hz2⟩ := normal odd (u+v) (by simp [u3,v3])
  refine ⟨k * q z * s, ?_, ?_, ?_⟩
  · rw [Int.cast_mul, Int.cast_mul, cast_q, hs, hk, hz, hb, mul_one]
  · rw [Int.cast_mul, Int.cast_mul, hs2, hk2, hz2, Int.cast_one, one_mul, one_mul]
  intro w hw hw3
  obtain ⟨x,hq,hx,hx3,hx2⟩ := trans w hw hw3
  refine ⟨fun i => k * mirror z x i, ?_, ?_, ?_, ?_⟩
  · rw [scale_q, mirror_q, hq]; ring
  · have eq : red m (mirror z x) = fun i => q (u+v) * v i := by
      rw [cast_mirror, hz, hx, mirror_mod u v hu hv]
    funext i
    change ((k * mirror z x i : ℤ) : ZMod m) = v i
    rw [Int.cast_mul, hk]
    change b * red m (mirror z x) i = v i
    rw [eq]
    exact (mul_assoc b (q (u+v)) (v i)).symm.trans (by rw [hb, one_mul])
  · simp [mirror,hx3,hz3]
  · rw [← hx2]
    funext i
    have e : (2 : ZMod 2) = 0 := by decide
    simp [red,mirror,hk2,hz2,e]

private lemma spin_one [NeZero m] (two : IsUnit (2 : ZMod m))
    (odd : ((m : ℤ) : ZMod 2) = 1) (v : Vec (ZMod m))
    (hv : q v = 1) (v3 : v 3 = 0) : Transport v := by
  let e : Vec (ZMod m) := axis 0
  have he : q e = 1 := axis_q _
  have start : Transport e := by
    refine ⟨1, by simp, by simp,fun w hw h3 => ⟨w,by simp,hw,h3,rfl⟩⟩
  obtain ⟨k, hk, h⟩ := sign two (v 1)
  let w : Vec (ZMod m) := fun i => k * axis 1 i
  have hw : q w = 1 := by unfold w; rw [scale_q, axis_q, hk, mul_one]
  have first : IsUnit (q (e+w)) := by
    have eq : q (e+w) = 2 := by
      norm_num [e, w, q, axis, Fin.sum_univ_four, hk]
    rwa [eq]
  have last : IsUnit (q (w+v)) := by
    have eq : q (w+v) = 2*(1+k*v 1) := by
      norm_num [w, q, axis, Fin.sum_univ_four] at hv ⊢
      linear_combination hv + hk
    rw [eq]
    exact two.mul h
  have e3 : e 3 = 0 := by norm_num [e,axis]
  have w3 : w 3 = 0 := by norm_num [w,axis]
  exact reflect3 odd hw hv w3 v3 last (reflect3 odd he hw e3 w3 first start)

private theorem spin_all [NeZero m] (two : IsUnit (2 : ZMod m))
    (odd : ((m : ℤ) : ZMod 2) = 1) :
    ∃ S : ℤ, (S : ZMod m) = 1 ∧ (S : ZMod 2) = 1 ∧
      ∀ w : Vec ℤ, red m w = axis 0 → w 3 = 0 →
      ∀ r : Vec (ZMod m), q r = 1 → r 3 = 0 →
      ∃ y : Vec ℤ, q y = S^2*q w ∧ red m y = r ∧ y 3 = 0 ∧ red 2 y = red 2 w := by
  classical
  let T := {v : Vec (ZMod m) // q v = 1 ∧ v 3 = 0}
  have ready (v : T) : Transport v.val := spin_one two odd _ v.property.1 v.property.2
  unfold Transport at ready
  choose s hs h2 tr using ready
  have prod (t : Finset T) : ((∏ v ∈ t, s v : ℤ) : ZMod m) = 1 := by simp [hs]
  have prod2 (t : Finset T) : ((∏ v ∈ t, s v : ℤ) : ZMod 2) = 1 := by simp [h2]
  refine ⟨∏ v : T, s v, prod _, prod2 _, ?_⟩
  intro w hw hw3 r hr hr3
  let v : T := ⟨r, hr,hr3⟩
  obtain ⟨x,hq,hx,hx3,hx2⟩ := tr v w hw hw3
  let k := ∏ t ∈ Finset.univ.erase v, s t
  refine ⟨fun i => k*x i, ?_, ?_, by simp [hx3], ?_⟩
  · rw [scale_q, hq, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ v)]
    change k ^ 2 * (s v ^ 2*q w) = (s v * k)^2*q w
    ring
  · funext i
    have hk : (k : ZMod m) = 1 := prod _
    simpa [red,hk] using (show (x i : ZMod m) = r i from congrFun hx i)
  · funext i
    have hk : (k : ZMod 2) = 1 := prod2 _
    simpa [red,hk] using congrFun hx2 i

lemma one_mod_two (M : ℤ) (odd : IsCoprime M 2) : M ≡ 1 [ZMOD 2] := by
  by_contra e
  have div : 2 ∣ M := by unfold Int.ModEq at e; omega
  obtain ⟨a,b,h⟩ := odd
  have hd : (2 : ℤ) ∣ a*M+b*2 :=
    dvd_add (dvd_mul_of_dvd_right div _) (dvd_mul_of_dvd_right (dvd_refl _) _)
  rw [h] at hd
  norm_num at hd

theorem integral_spin {m : ℤ} (hm : 0 < m) (odd : IsCoprime m 2) :
    ∃ S : ℤ, S ≡ 1 [ZMOD m] ∧ S ≡ 1 [ZMOD 2] ∧
      ∀ w : Vec ℤ, (∀ i, w i ≡ axis 0 i [ZMOD m]) → w 3 = 0 →
      ∀ v : Vec ℤ, q v ≡ 1 [ZMOD m] → v 3 = 0 →
      ∃ y : Vec ℤ, q y = S^2*q w ∧ (∀ i, y i ≡ v i [ZMOD m]) ∧
        y 3 = 0 ∧ ∀ i, y i ≡ w i [ZMOD 2] := by
  let M := m.toNat
  have pos : 0 < M := by unfold M; omega
  have : NeZero M := ⟨pos.ne'⟩
  have eq : (M : ℤ) = m := Int.toNat_of_nonneg hm.le
  have red0 : (m : ZMod M) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m M).mpr (by rw [eq])
  have two : IsUnit (2 : ZMod M) := by
    obtain ⟨a,b,h⟩ := odd
    apply IsUnit.of_mul_eq_one (b : ZMod M)
    have g := congrArg (fun z : ℤ => (z : ZMod M)) h
    simpa [red0, mul_comm] using g
  have bridge (a b : ℤ) : a ≡ b [ZMOD m] ↔ (a : ZMod M) = (b : ZMod M) := by
    rw [ZMod.intCast_eq_intCast_iff, eq]
  have b2 (a b : ℤ) : a ≡ b [ZMOD 2] ↔ (a : ZMod 2) = (b : ZMod 2) := by
    exact (ZMod.intCast_eq_intCast_iff a b 2).symm
  have om : ((M : ℤ) : ZMod 2) = 1 := by
    rw [eq]
    simpa using (b2 m 1).mp (one_mod_two m odd)
  obtain ⟨s,hs,h2,supply⟩ := spin_all two om
  refine ⟨s, (bridge _ _).mpr (by simpa using hs), (b2 _ _).mpr (by simpa using h2), ?_⟩
  intro w hw hw3 v hv hv3
  have qv : q (red M v) = 1 := by
    rw [← cast_q]
    simpa using (bridge _ _).mp hv
  have wr : red M w = axis 0 := by
    funext i
    simpa [red,axis] using (bridge _ _).mp (hw i)
  obtain ⟨y,hy,hy',hy3,hy2⟩ := supply w wr hw3 (red M v) qv (by simp [red,hv3])
  exact ⟨y,hy,fun i => (bridge _ _).mpr (congrFun hy' i),hy3,
    fun i => (b2 _ _).mpr (congrFun hy2 i)⟩

end Erdos338.Binary.Sphere
