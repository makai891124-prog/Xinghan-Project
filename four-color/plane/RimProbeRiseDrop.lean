import RimProbeRiseHeight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {a d : D} {r : D → ℤ}


/-- Correct the excess by a region gradient. -/
def ridgeShift (G : Hypermap D) (f r : D → ℤ) (e d : D) : ℤ :=
  sendOne G f e d + (r (G.edge d) - r d)

lemma ridgeShift.anti (h : G.Plain) (u : UnitStream G f) (r : D → ℤ) (e d : D) :
    ridgeShift G f r e (G.edge d) = -ridgeShift G f r e d := by
  simp only [ridgeShift,sendOne.anti h u,G.plain_eq h]
  ring

lemma crestOrder.previous (u : crestOrder G f r) (d : D) :
    r (G.edge (G.node d)) = r d :=
  (u.face _).symm.trans (congrArg r (G.nodeI (G.edgeK (G.node d))))

theorem ridgeShift.load (h : G.Cubic) (p : oneOff G f s e)
    (u : crestOrder G f r) (i : Site G) :
    divergence G (ridgeShift G f r e) i = signLoad s i := by
  rw [←p.target h]
  have q : sourceAt G (atSite G i) = i := at_site G i
  rw [←q,divergence.flag h,divergence.flag h]
  have a := u.previous (G.node (G.node (atSite G i)))
  rw [G.cubic_eq h] at a
  simp only [ridgeShift,u.previous,a]
  ring

end Frontier

end Xinghan.Plane
