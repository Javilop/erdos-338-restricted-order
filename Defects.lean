import LinearSize
import ClassicalSquares
/-! Exact counting form. The defective totals are in bijection with ordinary
    retained bags with a highest repeated positive label. -/
namespace Erdos338.Trades
open Multiset

def Survivor (A : Set ℕ) (h : ℕ) (e : Multiset ℕ × ℕ) : Prop :=
  Word A h e.1 ∧ Retain A h e.1 ∧ 0 < e.2 ∧ 1 < e.1.count e.2 ∧ Above e.1 e.2

theorem survivor_unique {A : Set ℕ} {h : ℕ} {e f : Multiset ℕ × ℕ}
    (se : Survivor A h e) (sf : Survivor A h f) (eq : e.1.sum = f.1.sum) : e = f := by
  obtain ⟨we,re,_,xe,ae⟩ := se
  obtain ⟨wf,rf,_,xf,af⟩ := sf
  have he := best_unique we wf ((retain_best we).mp re) ((retain_best wf).mp rf) eq
  apply Prod.ext he
  rcases lt_trichotomy e.2 f.2 with l|m|g
  · have := ae _ l
    rw [he] at this
    omega
  · exact m
  · have := af _ g
    rw [← he] at this
    omega

theorem survivor_defect {A : Set ℕ} {h : ℕ} {e : Multiset ℕ × ℕ}
    (se : Survivor A h e) : e.1.sum ∈ ordSumset A h ∧ e.1.sum ∉ resSumset A h := by
  rcases e with ⟨u,a⟩
  change u.sum ∈ ordSumset A h ∧ u.sum ∉ resSumset A h
  obtain ⟨wu,ru,ap,rep,_⟩ := se
  obtain ⟨c,he⟩ := separate (a:=a) (u:=u) rep
  obtain ⟨v,hv,vc,vs⟩ := Shadow.strip wu.1
  refine ⟨⟨v,hv,vc.trans wu.2.le,vs⟩,?_⟩
  rintro ⟨S,hs,sz,eq⟩
  have w : Word A h u := wu
  have r : Retain A h u := ru
  rw [he] at w r eq
  apply no_cover ap r
  apply accepts w (pad_word (u:=S.val) (fun x hx => hs x hx) sz) _ ap
  · intro x hx
    by_contra! hdup
    exact pad_unmarked (D:={x : ℕ | 0 < x}) (by simp) h S ⟨x,hx,hdup⟩
  · exact (eq.symm.trans (Finset.sum_val _).symm).trans (pad_sum _ _).symm

theorem defect_survivor {A : Set ℕ} {h n : ℕ} (ho : n ∈ ordSumset A h)
    (miss : n ∉ resSumset A h) : ∃ e, Survivor A h e ∧ e.1.sum = n := by
  obtain ⟨m,ha,hc,he⟩ := ho
  obtain ⟨u,wu,eu,bu⟩ := best_exists (pad_word ha hc)
  have e := eu.trans ((pad_sum h m).trans he)
  have bad : ¬ Above u 0 := by
    intro good
    apply miss
    refine repair (low_stable A h n) (m:=u) ⟨wu.1,wu.2.le,e⟩ ?_
    exact fun x hx => good x hx.2.1
  obtain ⟨a,ap,rep,hi⟩ := highest bad
  exact ⟨(u,a),⟨wu,(retain_best wu).mpr bu,ap,rep,hi⟩,e⟩

theorem defect_bijection (A : Set ℕ) (h : ℕ) :
    Set.BijOn (fun e : Multiset ℕ × ℕ => e.1.sum) {e | Survivor A h e}
      (ordSumset A h \ resSumset A h) := by
  refine ⟨fun _ h => survivor_defect h,fun _ he _ hf eq => survivor_unique he hf eq,?_⟩
  exact fun _ h => defect_survivor h.1 h.2

end Erdos338.Trades
