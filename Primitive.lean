import Equality
/-!
Primitive equal-degree identities in the alphabet. Either side may repeat.
The actual exchange requests are defined in Intervals.lean.
-/
namespace Erdos338.Trades
open Multiset

def Balanced (p q : Multiset ℕ) : Prop := p.card = q.card ∧ p.sum = q.sum

def Irreducible (p q : Multiset ℕ) : Prop :=
  ∀ s ≤ p, ∀ t ≤ q, Balanced s t → s.card = 0 ∨ s.card = p.card

def Apart (p q : Multiset ℕ) : Prop := ∀ b ∈ q, b ∉ p

def Primitive (A : Set ℕ) (h : ℕ) (p q : Multiset ℕ) : Prop :=
  (∀ x ∈ p, x ∈ alphabet A) ∧ (∀ x ∈ q, x ∈ alphabet A) ∧
  0 < p.card ∧ p.card ≤ h ∧ Apart p q ∧ Balanced p q ∧ Irreducible p q

theorem totals_sub {u v : Multiset ℕ} (h : v ≤ u) :
    (u - v).card + v.card = u.card ∧ (u - v).sum + v.sum = u.sum := by
  rw [← card_add, ← sum_add, Multiset.sub_add_cancel h]
  exact ⟨rfl,rfl⟩

theorem cancel {p q s t : Multiset ℕ} (hp : s ≤ p) (hq : t ≤ q)
    (h : Balanced p q) (e : Balanced s t) : Balanced (p-s) (q-t) := by
  obtain ⟨a,b⟩ := totals_sub hp
  obtain ⟨c,d⟩ := totals_sub hq
  obtain ⟨i,j⟩ := h
  obtain ⟨k,l⟩ := e
  constructor <;> omega

theorem min_trade {u v : Multiset ℕ} {a : ℕ} (h : Balanced u v) (ha : a ∈ u) :
    ∃ p ≤ u, ∃ q ≤ v, a ∈ p ∧ Balanced p q ∧ Irreducible p q := by
  classical
  let R (k : ℕ) := ∃ p ≤ u, ∃ q ≤ v, a ∈ p ∧ Balanced p q ∧ p.card = k
  have hex : ∃ k, R k := ⟨_,u,le_rfl,v,le_rfl,ha,h,rfl⟩
  obtain ⟨p,hp,q,hq,ap,hb,he⟩ := Nat.find_spec hex
  refine ⟨p,hp,q,hq,ap,hb,?_⟩
  intro s hs t ht st
  by_cases hw : a ∈ s
  · have le := Nat.find_min' hex (m:=s.card) ⟨s,hs.trans hp,t,ht.trans hq,hw,st,rfl⟩
    exact .inr (le_antisymm (card_le_card hs) (he.trans_le le))
  · have am : a ∈ p-s := mem_sub.mpr (by
      have := count_eq_zero.mpr hw
      have := count_pos.mpr ap
      omega)
    have le := Nat.find_min' hex (m:=(p-s).card)
      ⟨p-s,(Multiset.sub_le_self _ _).trans hp,q-t,(Multiset.sub_le_self _ _).trans hq,
        am,cancel hs ht hb st,rfl⟩
    have := (totals_sub hs).1
    exact .inl (by omega)

theorem split {A : Set ℕ} {h a : ℕ} {u v : Multiset ℕ}
    (hu : Word A h u) (hv : Word A h v) (e : u.sum = v.sum) (ha : v.count a < u.count a) :
    ∃ p q, Primitive A h p q ∧ a ∈ p ∧ p ≤ u ∧ q ≤ v-u := by
  have bal : Balanced u v := ⟨hu.2.trans hv.2.symm,e⟩
  have rem : Balanced (u-v) (v-u) := by
    have w := cancel (inter_le_left (s:=u) (t:=v)) (inter_le_right (s:=u) (t:=v))
      bal (show Balanced (u ∩ v) (u ∩ v) from ⟨rfl,rfl⟩)
    rwa [sub_inter,inter_comm u v,sub_inter] at w
  obtain ⟨p, hp, q, hq, ap, b, ir⟩ := min_trade rem (mem_sub.mpr ha)
  have pl := hp.trans (Multiset.sub_le_self _ _)
  have ql := hq.trans (Multiset.sub_le_self _ _)
  refine ⟨p,q,⟨fun x hx => hu.1 _ (mem_of_le pl hx), fun x hx => hv.1 _ (mem_of_le ql hx),
    ?_,(card_le_card pl).trans hu.2.le,?_,b,ir⟩,ap,pl,hq⟩
  · exact (count_pos.mpr ap).trans_le (count_le_card _ _)
  · intro x xq xp
    exact (mem_sub.mp (mem_of_le hp xp)).not_ge (mem_sub.mp (mem_of_le hq xq)).le

end Erdos338.Trades
