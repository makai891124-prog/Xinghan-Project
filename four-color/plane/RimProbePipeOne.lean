import RimProbePipeSelect

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

theorem signLoad.fixed (h : G.PlainCubic) (s : Site G → Bool) :
    fitsCuts G (signLoad s) ↔ ∃ M, Cover G M (sameEnds G s) := by
  rw [fitsCuts.iff h]
  constructor
  · rintro ⟨f,p,r⟩
    exact ⟨quietEdge f,p.perfect h.cubic r,sameEnds.parity h.plain s,p.contains h.cubic r⟩
  rintro ⟨M,c⟩
  exact ⟨pairDrive G s M,pairDrive.bounded c,pairDrive.exact c.matchG s⟩

theorem signLoad.exists_sign (h : G.PlainCubic) (d : G.Planar) :
    (∃ s : Site G → Bool, fitsCuts G (signLoad s)) ↔ G.FourColorable := by
  rw [tait_iff d h]
  constructor
  · rintro ⟨s,r⟩
    obtain ⟨M,c⟩ := (signLoad.fixed h s).mp r
    obtain ⟨z,t⟩ := c.sheet h d
    exact ⟨_,c.tait t⟩
  rintro ⟨a,t⟩
  have c := write_cover h.plain t
  obtain ⟨s,k⟩ := sameEnds.label h.plain d c.joinG
  rw [k] at c
  exact ⟨s,(signLoad.fixed h s).mpr ⟨_,c⟩⟩

end Frontier

end Xinghan.Plane
