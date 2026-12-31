import RimProbeRiseLink

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}

/-- The exact obstruction in the vertex graph, for the *fixed* signs. -/
theorem FlatPrint.cyclic_iff (p : FlatPrint R S G k)
    (h : G.PlainCubic) (q : p.justEdge z e) :
    fitsCuts G (signLoad (plugSign G (p.current z) e)) ↔
      ¬connect (stepPaint R z priorHue) (p.tag (G.edge e)) (p.tag e) := by
  rw [(p.clipped h q).dual p.draw.planar h,(p.open_pair h.cubic q).crest,p.crest]

theorem FlatPrint.sign_cycle (p : FlatPrint R S G k)
    (h : G.PlainCubic) (q : p.justEdge z e) :
    (∃ U, oneBarrier G (sendOne G (p.current z) e)
      (sourceAt G e) (targetAt G e) U) ↔
      connect (stepPaint R z priorHue) (p.tag (G.edge e)) (p.tag e) := by
  have u := ((p.clipped h q).near.pass h).symm.trans (p.cyclic_iff h q)
  exact not_iff_not.mp u

theorem FlatPrint.match_cycle (p : FlatPrint R S G k)
    (h : G.PlainCubic) (q : p.justEdge z e) :
    (∃ M, Cover G M (sameEnds G (plugSign G (p.current z) e))) ↔
      ¬connect (stepPaint R z priorHue) (p.tag (G.edge e)) (p.tag e) :=
  (signLoad.fixed h _).symm.trans (p.cyclic_iff h q)

end Frontier

end Xinghan.Plane
