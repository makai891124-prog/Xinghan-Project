import RimProbeRiseMove

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}

/-- A single wrong adjacency, in the original vertex set. -/
structure soloPaint (R : V → V → Prop) (z : S → Hue) (x y : S) : Prop where
  link : R x y
  equal : z x = z y
  all : ∀ i j : S, R i j → z i = z j → (i = x ∧ j = y) ∨ (i = y ∧ j = x)

theorem FlatPrint.solo (p : FlatPrint R S G k) (q : p.justEdge z e) :
    soloPaint R z (p.tag e) (p.tag (G.edge e)) := by
  refine ⟨p.live _,q.1,?_⟩
  intro i j a u
  obtain ⟨d,v,w⟩ := p.link (a:=i) (b:=j) a
  rcases q.2 d (by rw [v,w,u]) with rfl|rfl
  · exact .inl ⟨v.symm,w.symm⟩
  rw [p.draw.flip] at w
  exact .inr ⟨v.symm,w.symm⟩

lemma soloPaint.rev (m : Neighbours R) (q : soloPaint R z x y) :
    soloPaint R z y x :=
  ⟨m.back _ _ q.link,q.equal.symm,fun i j a h => (q.all i j a h).symm⟩

lemma soloPaint.rename (q : soloPaint R z x y) (h : Injective σ) :
    soloPaint R (σ ∘ z) x y :=
  ⟨q.link,congrArg σ q.equal,fun _ _ a r => q.all _ _ a (h r)⟩

end Frontier

end Xinghan.Plane
