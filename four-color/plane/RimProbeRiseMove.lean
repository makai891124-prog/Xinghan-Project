import RimProbeRiseGradient

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}

theorem FlatPrint.lift_follow (p : FlatPrint R S G k)
    (b : connect (stepPaint R z priorHue) (p.tag a) y) :
    ∀ d, p.tag d = y → connect (crestStep G (p.current z)) a d := by
  induction b with
  | refl =>
    intro d g
    exact connect_of_rel (.inl ((p.label _ _).mp g.symm))
  | @tail v w _ u ih =>
    obtain ⟨i,b,c⟩ := p.link (a:=v) (b:=w) u.1
    have t : p.current z i = 1 := by
      rw [FlatPrint.current,b,c]
      exact (priorHue.iff _ _).mp u.2
    intro d g
    apply connect_trans (ih i b)
    have l : crestStep G (p.current z) i (G.edge i) := .inr ⟨t,rfl⟩
    exact connect_trans (connect_of_rel l)
      (connect_of_rel (.inl ((p.label _ _).mp (c.trans g.symm))))

theorem FlatPrint.crest (p : FlatPrint R S G k) (z : S → Hue) (e : D) :
    crestLoop G (p.current z) e ↔
      connect (stepPaint R z priorHue) (p.tag (G.edge e)) (p.tag e) :=
  ⟨fun t => p.follow t,fun t => p.lift_follow t _ rfl⟩

end Frontier

end Xinghan.Plane
