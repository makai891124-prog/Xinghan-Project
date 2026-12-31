import RimProbeRiseDrop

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


theorem ridgeShift.bounded (h : G.Plain) (p : oneOff G f s e)
    (a : ¬crestLoop G f e) :
    UnitStream G (ridgeShift G f (crestHeight G f e) e) := by
  refine ⟨anti h p.near.toUnitStream _ e,?_⟩
  intro d
  unfold ridgeShift
  by_cases v : d = e
  · rw [v,p.spike h,(crestHeight.drop a).1,(crestHeight.drop a).2]
    omega
  have w : sendOne G f e d ≤ f d := by
    rw [sendOne,ite_eq_right v]
    split <;> omega
  have z := p.near.le d
  by_cases y : f d = 1
  · have l := (crestHeight.mono G f e).edge d y
    omega
  have r := crestHeight.bounds G f e (G.edge d)
  have j := crestHeight.bounds G f e d
  omega

theorem oneOff.repair (h : G.PlainCubic) (p : oneOff G f s e)
    (a : ¬crestLoop G f e) : fitsCuts G (signLoad s) :=
  (fitsCuts.iff h _).mpr ⟨_,ridgeShift.bounded h.plain p a,
    ridgeShift.load h.cubic p (crestHeight.mono G f e)⟩

theorem oneOff.dual (hp : G.Planar) (h : G.PlainCubic)
    (p : oneOff G f s e) : fitsCuts G (signLoad s) ↔ ¬crestLoop G f e := by
  refine ⟨fun q => ?_, p.repair h⟩
  obtain ⟨_,u,a⟩ := p.descend hp h q
  exact u.no_loop a

end Frontier

end Xinghan.Plane
