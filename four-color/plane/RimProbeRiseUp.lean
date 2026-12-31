import RimProbeRiseStep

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


theorem oneOff.potential (hp : G.Planar) (h : G.PlainCubic)
    (p : oneOff G f s e) (u : UnitStream G g)
    (w : ∀ i, divergence G g i = signLoad s i) :
    ∃ r, Potential G (fun x => g x - sendOne G f e x) r := by
  apply integral_potential hp h
  · intro x
    rw [u.anti,sendOne.anti h.plain p.near.toUnitStream]
    ring
  intro x
  have y := (w (sourceAt G x)).trans (p.target h.cubic (sourceAt G x)).symm
  rw [divergence.flag h.cubic,divergence.flag h.cubic] at y
  omega

theorem oneOff.descend (hp : G.Planar) (h : G.PlainCubic)
    (p : oneOff G f s e) (q : fitsCuts G (signLoad s)) :
    ∃ r, crestOrder G f r ∧ r (G.edge e) < r e := by
  obtain ⟨g,u,w⟩ := (fitsCuts.iff h _).mp q
  obtain ⟨r,v⟩ := p.potential hp h u w
  refine ⟨r,⟨v.face,?_⟩,?_⟩
  · intro a l
    rw [v.edge]
    have j := p.tops l
    have t := u.le a
    omega
  rw [v.edge,p.spike h.plain]
  have t := u.le e
  omega

end Frontier

end Xinghan.Plane
