import BinarySphere

/- Residue conditions for distinct positive summands. We add one odd
   modulus per test, independently of the size and coordinates of X. -/
namespace Erdos338.Binary.Sphere
set_option autoImplicit false

abbrev Test := Fin 4 × Fin 4

def valNum (d : ℤ) (x y : Vec ℤ) (i : Fin 4) := x i ^ 2 + d * y i ^ 2

def barrier (d : ℤ) (x y : Vec ℤ) (p : Test) : ℤ :=
  if p.1 = p.2 then y p.1 else valNum d x y p.1 - valNum d x y p.2

lemma q_congr {m : ℤ} {u v : Vec ℤ} (h : ∀ i, u i ≡ v i [ZMOD m]) :
    q u ≡ q v [ZMOD m] := by
  simp only [q, Fin.sum_univ_four]
  exact (((h 0).pow 2).add ((h 1).pow 2) |>.add ((h 2).pow 2)).add ((h 3).pow 2)

lemma barrier_congr {m d : ℤ} {x u v : Vec ℤ} (p : Test)
    (h : ∀ i, u i ≡ v i [ZMOD m]) :
    barrier d x u p ≡ barrier d x v p [ZMOD m] := by
  have eq (i : Fin 4) : valNum d x u i ≡ valNum d x v i [ZMOD m] :=
    (Int.ModEq.refl _).add (((h i).pow 2).mul_left d)
  unfold barrier
  split
  · exact h _
  · exact (eq _).sub (eq _)

lemma safe_axis {k d : ℤ} (hd : 0 < d) (hk : 2*d < k) (x : Vec ℤ) (p : Test) :
    ∃ u : Vec ℤ, q u = 1 ∧ ¬k ∣ barrier d x u p := by
  obtain ⟨i,j⟩ := p
  by_cases e : i = j
  · refine ⟨axis i, axis_q i, ?_⟩
    simp only [barrier, e, axis, ite_true]
    intro h
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h
    omega
  by_cases h : k ∣ barrier d x (axis i) (i,j)
  · refine ⟨axis j, axis_q j, ?_⟩
    intro g
    have diff := dvd_sub h g
    have eq : barrier d x (axis i) (i,j) - barrier d x (axis j) (i,j) = 2*d := by
      simp only [barrier, valNum, e, Ne.symm e, axis, ite_false, ite_true]
      ring
    rw [eq] at diff
    exact (not_le_of_gt hk) (Int.le_of_dvd (by omega) diff)
  · exact ⟨axis i, axis_q i, h⟩

theorem prepare {A d : ℤ} (ha : 0 < A) (odd : IsCoprime A 2) (hd : 0 < d)
    (F : Finset Test) : ∃ m : ℤ, 0 < m ∧ A ∣ m ∧ IsCoprime m 2 ∧
      ∀ x y : Vec ℤ, q y ≡ 1 [ZMOD A] →
      ∃ z : Vec ℤ, q z ≡ 1 [ZMOD m] ∧ (∀ i, z i ≡ y i [ZMOD A]) ∧
        ∀ p ∈ F, ¬m ∣ barrier d x z p := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨A, ha, dvd_refl _, odd, fun _ y hy =>
      ⟨y,hy,fun _ => Int.ModEq.refl _, by simp⟩⟩
  | @insert p F _ ih =>
    obtain ⟨m, hm, ha', odd', supply⟩ := ih
    let k := 2*d*m + 1
    have hk : 2*d < k := by unfold k; nlinarith
    have co : IsCoprime m k := ⟨-(2*d),1, by unfold k; ring⟩
    have ko : IsCoprime k 2 := ⟨1,-(d*m), by unfold k; ring⟩
    refine ⟨m*k, mul_pos hm (by omega), dvd_mul_of_dvd_left ha' _,
      odd'.mul_left ko, ?_⟩
    intro x y hy
    obtain ⟨z,hz,zy,safe⟩ := supply x y hy
    obtain ⟨u,hu,ok⟩ := safe_axis hd hk x p
    let w : Vec ℤ := fun i => k*z i + (1-k)*u i
    have wm (i : Fin 4) : w i ≡ z i [ZMOD m] := by
      exact Int.modEq_iff_dvd.mpr ⟨2*d*(u i - z i), by unfold w k; ring⟩
    have wk (i : Fin 4) : w i ≡ u i [ZMOD k] := by
      exact Int.modEq_iff_dvd.mpr ⟨u i - z i, by unfold w; ring⟩
    refine ⟨w, Int.modEq_iff_dvd.mpr (co.mul_dvd ((q_congr wm).trans hz).dvd ?_),
      fun i => (Int.ModEq.of_dvd ha' (wm i)).trans (zy i), ?_⟩
    · exact (hu ▸ q_congr wk : q w ≡ 1 [ZMOD k]).dvd
    intro l hl bad
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ok ((barrier_congr _ wk).dvd_iff.mp (dvd_of_mul_left_dvd bad))
    · exact safe l hl ((barrier_congr _ wm).dvd_iff.mp (dvd_of_mul_right_dvd bad))

lemma integral_radius {m : ℤ} (hm : 0 < m) (odd : IsCoprime m 2) :
    ∃ S : ℤ, S ≡ 1 [ZMOD m] ∧ ∀ v : Vec ℤ, q v ≡ 1 [ZMOD m] →
      ∃ y : Vec ℤ, q y = S^2 ∧ ∀ i, y i ≡ v i [ZMOD m] := by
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
  obtain ⟨s,hs,supply⟩ := common_radius two
  refine ⟨s, (bridge _ _).mpr (by simpa using hs), ?_⟩
  intro v hv
  have qv : q (red M v) = 1 := by
    rw [← cast_q]
    simpa using (bridge _ _).mp hv
  obtain ⟨y,hy,hy'⟩ := supply _ qv
  exact ⟨y,hy,fun i => (bridge _ _).mpr (congrFun hy' i)⟩

theorem separate {A d : ℤ} (ha : 0 < A) (odd : IsCoprime A 2) (hd : 0 < d) :
    ∃ S : ℤ, S ≡ 1 [ZMOD A] ∧
      ∀ x r : Vec ℤ, q r ≡ 1 [ZMOD A] →
      ∃ y : Vec ℤ, q y = S^2 ∧ (∀ i, y i ≡ r i [ZMOD A]) ∧
        (∀ i, y i ≠ 0) ∧ Function.Injective (valNum d x y) := by
  obtain ⟨m, hm, am, om, prep⟩ := prepare ha odd hd Finset.univ
  obtain ⟨s, hs, lift⟩ := integral_radius hm om
  refine ⟨s, Int.ModEq.of_dvd am hs, ?_⟩
  intro x r hr
  obtain ⟨z,hz,zr,good⟩ := prep x r hr
  obtain ⟨y,hy,yz⟩ := lift z hz
  have avoids (p : Test) : barrier d x y p ≠ 0 := by
    intro he
    apply good p (Finset.mem_univ _)
    apply (barrier_congr p yz).dvd_iff.mp
    rw [he]
    exact dvd_zero m
  refine ⟨y,hy,fun i => (Int.ModEq.of_dvd am (yz i)).trans (zr i), ?_, ?_⟩
  · intro i
    simpa [barrier] using avoids (i,i)
  · intro i j h
    by_contra e
    apply avoids (i,j)
    simp [barrier, e, h]

end Erdos338.Binary.Sphere
