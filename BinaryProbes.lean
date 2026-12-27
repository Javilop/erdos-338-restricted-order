import BinaryPrefix

/-! A lower bound against every nonadaptive decision procedure on the
first eleven positions. Nine pairs of forms suffice. Four singletons
force four positions, two disjoint edges force two more, and a disjoint
triangle forces two. The argument allows repetitions and position zero. -/

namespace Erdos338.Binary
set_option autoImplicit false
open scoped Classical in
/-- Answers in the order of the fixed questions, including repetitions. -/
noncomputable def replies (q : List ℕ) (A : Set ℕ) : List Bool :=
  q.map fun n => decide (n ∈ A)

private abbrev Form := ℤ × ℤ × ℤ

private def imageOf (u : Form) := values u.1 u.2.1 u.2.2
private def prefixOf (u : Form) := visible u.1 u.2.1 u.2.2 11

/-- A bounded certificate for the small examples. Any common positive
divisor is bounded by the positive first coefficient. -/
private abbrev ValidForm (u : Form) :=
  let a := u.1
  let b := u.2.1
  let c := u.2.2
  (0 < a ∧ 0 ≤ b ∧ b ≤ a ∧ a ≤ c) ∧ b^2 < 4*a*c ∧ a ≤ 12 ∧
  ∀ i : Fin 13, let d : ℤ := i.val
    0 < d → d ∣ a → d ∣ b → d ∣ c → d = 1

private theorem valid_image {u : Form} (h : ValidForm u) :
    Family (imageOf u) ∧ initial (imageOf u) 11 = prefixOf u := by
  obtain ⟨r,hp,ha,hg⟩ := h
  refine ⟨⟨_,_,_,⟨r.1,hp⟩,?_,rfl⟩,read_box r le_rfl⟩
  intro d hd da db dc
  have := Int.le_of_dvd r.1 da
  have g := hg ⟨d.toNat,by omega⟩
  dsimp only at g
  rw [Int.toNat_of_nonneg hd.le] at g
  exact g hd da db dc

private abbrev Contrast (u v : Form) (D : List ℕ) :=
  ValidForm u ∧ ValidForm v ∧ prefixOf u ∈ rows ∧ prefixOf v ∉ rows ∧
    ∀ i : Fin 12, (i.val ∉ D ↔ (i.val ∈ prefixOf u ↔ i.val ∈ prefixOf v))

private theorem contrasts :
    Contrast (2,0,5) (5,4,7) [2] ∧
    Contrast (1,0,3) (1,1,7) [3] ∧
    Contrast (1,0,10) (1,1,9) [10] ∧
    Contrast (1,0,10) (1,0,9) [11] ∧
    Contrast (1,0,5) (5,2,6) [1,4] ∧
    Contrast (1,0,5) (1,0,4) [6,8] ∧
    Contrast (2,0,5) (2,1,12) [5,7] ∧
    Contrast (2,0,5) (2,0,7) [5,9] ∧
    Contrast (2,0,5) (2,2,5) [7,9] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

open scoped Classical

private theorem must_hit {q : List ℕ} (limit : ∀ i ∈ q, i ≤ 11)
    {P : List Bool → Prop}
    (correct : ∀ A : Set ℕ, Family A → (initial A 11 ∈ rows ↔ P (replies q A)))
    {u v : Form} {D : List ℕ} (e : Contrast u v D) :
    ∃ i ∈ q, i ∈ D := by
  obtain ⟨hu,hv,yes,no,diff⟩ := e
  obtain ⟨fu,eu⟩ := valid_image hu
  obtain ⟨fv,ev⟩ := valid_image hv
  by_contra! h
  have same : replies q (imageOf u) = replies q (imageOf v) := by
    apply List.map_congr_left
    intro i hi
    have le := limit i hi
    have eq := (diff ⟨i, by omega⟩).mp (h i hi)
    change i ∈ prefixOf u ↔ i ∈ prefixOf v at eq
    rw [← eu, ← ev, mem_initial, mem_initial, and_iff_right le, and_iff_right le] at eq
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, decide_eq_true_iff, eq])
  have p := (correct _ fu).mp (eu.symm ▸ yes)
  rw [same] at p
  exact no (ev ▸ (correct _ fv).mpr p)

/-- The lower bound for recognizing the six rows is independent of the
arithmetic classification. The predicate on the ordered bits is arbitrary. -/
theorem fixed_rows_lower (q : List ℕ) (limit : ∀ i ∈ q, i ≤ 11)
    (P : List Bool → Prop)
    (correct : ∀ A : Set ℕ, Family A → (initial A 11 ∈ rows ↔ P (replies q A))) :
    8 ≤ q.length := by
  obtain ⟨t2,t3,t10,t11,t14,t68,t57,t59,t79⟩ := contrasts
  have single : ∀ {i : ℕ} {u v}, Contrast u v [i] → i ∈ q := by
    intro i u v e
    obtain ⟨x,hx,he⟩ := must_hit limit correct e
    rwa [List.mem_singleton.mp he] at hx
  obtain ⟨x,hx,sx⟩ := must_hit limit correct t14
  obtain ⟨y,hy,sy⟩ := must_hit limit correct t68
  have triangle : ∃ z ∈ q, ∃ w ∈ q, z ≠ w ∧ z ∈ [5,7,9] ∧ w ∈ [5,7,9] := by
    by_cases h : 5 ∈ q
    · obtain ⟨w,hw,sw⟩ := must_hit limit correct t79
      refine ⟨5,h,w,hw,?_⟩
      clear * - sw
      simp at sw ⊢
      omega
    · obtain ⟨z,hz,sz⟩ := must_hit limit correct t57
      obtain ⟨w,hw,sw⟩ := must_hit limit correct t59
      refine ⟨z,hz,w,hw,?_⟩
      have nz : z ≠ 5 := fun e => h (e ▸ hz)
      have nw : w ≠ 5 := fun e => h (e ▸ hw)
      clear * - sz sw nz nw
      simp at sz sw ⊢
      omega
  obtain ⟨z,hz,w,hw,hne,sz,sw⟩ := triangle
  let L : List ℕ := [2,3,10,11,x,y,z,w]
  have sub : L ⊆ q := by
    simp only [L, List.cons_subset]
    exact ⟨single t2,single t3,single t10,single t11,hx,hy,hz,hw,List.nil_subset q⟩
  have nd : L.Nodup := by
    clear * - sx sy sz sw hne L
    simp [L] at sx sy sz sw ⊢
    omega
  exact nd.length_le_of_subset sub

/-- Any fixed list deciding inequality on the promised family has at
least eight entries if all questions are through position eleven. -/
theorem fixed_lower (T : Classification) (q : List ℕ) (limit : ∀ i ∈ q, i ≤ 11)
    (P : List Bool → Prop)
    (correct : ∀ A : Set ℕ, Family A →
      (basisOrder A ≠ restrictedOrder A ↔ P (replies q A))) :
    8 ≤ q.length :=
  fixed_rows_lower q limit P fun A h => (prefix_iff T h).symm.trans (correct A h)

/-- The same lower bound when the predicate reports equality. -/
theorem fixed_equality_lower (T : Classification) (q : List ℕ) (limit : ∀ i ∈ q, i ≤ 11)
    (P : List Bool → Prop)
    (correct : ∀ A : Set ℕ, Family A →
      (basisOrder A = restrictedOrder A ↔ P (replies q A))) :
    8 ≤ q.length :=
  fixed_lower T q limit (fun bits => ¬ P bits) fun A h => not_congr (correct A h)

private def selected : List ℕ → List Bool → List ℕ
  | i :: q, b :: bits => if b then i :: selected q bits else selected q bits
  | _, _ => []

private theorem selected_map (q : List ℕ) (f : ℕ → Bool) :
    selected q (q.map f) = q.filter f := by
  induction q with
  | nil => rfl
  | cons i q ih => simp only [List.map_cons, selected, ih, List.filter_cons]

/-- Sharp query budget, with questions in [1,11] and unrestricted decoding. -/
theorem fixed_minimum (T : Classification) (k : ℕ) :
    (∃ q : List ℕ, q.length ≤ k ∧ (∀ i ∈ q, 1 ≤ i ∧ i ≤ 11) ∧
      ∃ P : List Bool → Prop, ∀ A : Set ℕ, Family A →
        (basisOrder A ≠ restrictedOrder A ↔ P (replies q A))) ↔ 8 ≤ k := by
  constructor
  · rintro ⟨q,hq,hl,P,H⟩
    exact (fixed_lower T q (fun i hi => (hl i hi).2) P H).trans hq
  · intro hk
    refine ⟨probes,query_card.1.le.trans hk,query_card.2.2.1,
      fun bits => projections.contains (selected probes bits) = true,?_⟩
    intro A h
    simp only [replies, selected_map]
    exact (smaller_tests T h).1

end Erdos338.Binary
