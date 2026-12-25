import Arrows
import Duplicate

/-! Local-to-global equivalence for the two lists of arrows. -/
namespace Erdos338.Trades
open Multiset

theorem conformal {A : Set ℕ} {a h : ℕ} {u v : Multiset ℕ}
    (hu : Word A h u) (hv : Word A h v) (e : u.sum = v.sum) (ha : v.count a < u.count a) :
    ∃ p q, Primitive A h p q ∧ a ∈ p ∧ p ≤ u-v ∧ q ≤ v-u := by
  have bal : Balanced u v := ⟨hu.2.trans hv.2.symm,e⟩
  have rem : Balanced (u-v) (v-u) := by
    have w := cancel (inter_le_left (s:=u) (t:=v)) (inter_le_right (s:=u) (t:=v))
      bal (show Balanced (u ∩ v) (u ∩ v) from ⟨rfl,rfl⟩)
    rwa [sub_inter,inter_comm u v,sub_inter] at w
  obtain ⟨p,hp,q,hq,ap,b,ir⟩ := min_trade rem (mem_sub.mpr ha)
  have pl := hp.trans (Multiset.sub_le_self _ _)
  have ql := hq.trans (Multiset.sub_le_self _ _)
  refine ⟨p,q,⟨fun x hx => hu.1 _ (mem_of_le pl hx), fun x hx => hv.1 _ (mem_of_le ql hx),
    ?_,(card_le_card pl).trans hu.2.le,?_,b,ir⟩,ap,hp,hq⟩
  · exact (count_pos.mpr ap).trans_le (count_le_card _ _)
  · intro x xq xp
    exact (mem_sub.mp (mem_of_le hp xp)).not_ge (mem_sub.mp (mem_of_le hq xq)).le

theorem flip_identity {A : Set ℕ} {h : ℕ} {p q : Multiset ℕ}
    (hpr : Primitive A h p q) : Primitive A h q p := by
  obtain ⟨pw,qw,pos,sz,dis,⟨ec,es⟩,ir⟩ := hpr
  refine ⟨qw,pw,by omega,by omega,fun x xp xq => dis x xq xp,⟨ec.symm,es.symm⟩,?_⟩
  rintro s hs t ht ⟨ce,se⟩
  have := ir t ht s hs ⟨ce.symm,se.symm⟩
  omega

theorem veto_of_equiv {u v q : Multiset ℕ} {a : ℕ} (hq : q ≤ v-u)
    (e : ∀ b, a < b → excess v b = excess u b) : Veto u q a := by
  intro b hb h
  have lt := mem_sub.mp (mem_of_le hq hb)
  have sub := count_le_of_le b (hq.trans (Multiset.sub_le_self _ _))
  have ee := e b h
  simp only [excess,ite_eq_right (show b ≠ 0 by omega)] at ee
  exact ⟨by omega,count_eq_zero.mp (by omega)⟩

theorem retain_best {A : Set ℕ} {h : ℕ} {u : Multiset ℕ}
    (hu : Word A h u) : Retain A h u ↔ Best A h u := by
  constructor
  · intro r v hv e g
    rcases g with g|⟨eq,g⟩
    · obtain ⟨a,lt,ee⟩ := first_strict (excess_bound _ _) g
      have ap : a ≠ 0 := by rintro rfl; simp [excess] at lt
      simp only [excess,ite_eq_right ap] at lt
      obtain ⟨p,q,pr,ma,pl,ql⟩ := conformal (a:=a) hu hv e.symm (by omega)
      exact r p q pr (pl.trans (Multiset.sub_le_self _ _))
        (.inl ⟨a,ma,Nat.pos_of_ne_zero ap,by omega,veto_of_equiv ql ee⟩)
    · obtain ⟨a,lt,ee⟩ := first_strict (counts_bound _ _) g
      obtain ⟨q,p,pr,ma,ql,pl⟩ := conformal (a:=a) hv hu e lt
      apply r p q (flip_identity pr) (pl.trans (Multiset.sub_le_self _ _))
      refine .inr ⟨⟨a,ma,?_⟩,veto_of_equiv ql (fun _ _ => congrFun eq _)⟩
      intro x hx
      have l := mem_sub.mp (mem_of_le pl hx)
      rcases lt_trichotomy x a with h|rfl|ha
      · exact h
      · exact (lt.not_ge l.le).elim
      · exact (l.ne (ee x ha).symm).elim
  · intro b p q hp hl ht
    obtain ⟨wv,e⟩ := exchange hu hp hl
    apply b _ wv e
    rcases ht with f|s
    · exact first_better hp.2.2.2.2.1 f
    · exact second_better s

end Erdos338.Trades
