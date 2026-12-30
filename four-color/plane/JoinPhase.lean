import JoinTwoCuts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}


structure Sheet (G : Hypermap D) (M H z : D → Bool) : Prop where
  across : ∀ x, z (G.edge x) = ((z x ^^ (! M x)) ^^ (! H x))
  turn : ∀ x, z (G.node x) = (z x ^^ (! M (G.node x)))

lemma Sheet.around [Fintype D] (h : G.Plain) (p : Both G M) (t : Sheet G M H z) (x : D) :
    z (G.face x) = (z x ^^ (! H x)) := by
  have e := t.turn (G.face x)
  have d : G.node (G.face x) = G.edge x := by
    have v := G.edgeK (G.edge x)
    rw [G.plain_eq h] at v
    exact v
  rw [d,t.across,p] at e
  generalize z (G.face x) = y at e ⊢
  generalize z x = w at e ⊢
  generalize M x = m at e
  generalize H x = b at e ⊢
  cases w <;> cases m <;> cases b <;> cases y <;> first | rfl | contradiction

variable [Fintype D]

structure Cover (G : Hypermap D) [Fintype D] (M H : D → Bool) : Prop where
  matchG : Perfect G M
  joinG : Parity G H
  sub : ∀ x, H x = true → M x = true

theorem Cover.sheet (h : G.PlainCubic) (hp : G.Planar) (c : Cover G M H) :
    ∃ z, Sheet G M H z := by
  obtain ⟨u,b⟩ := (putFace G M).integrate hp (c.matchG.flat h)
  obtain ⟨v,d⟩ := (putNode c.joinG.both).integrate hp (c.joinG.flat h.plain)
  refine ⟨fun x => u x ^^ v x,?_,?_⟩
  · intro x
    have e : u (G.edge x) = (u x ^^ (! M x)) := b.edge x
    have f : v (G.edge x) = (v x ^^ (! H x)) := d.edge x
    rw [e,f]
    cases u x <;> cases v x <;> cases M x <;> cases H x <;> rfl
  intro x
  have e : u (G.node x) = (u x ^^ (! M (G.node x))) := b.node x
  have f : v (G.node x) = v x := d.node x
  rw [e,f]
  cases u x <;> cases v x <;> cases M (G.node x) <;> rfl

end Pairing

end Xinghan.Plane
