import RimProbePipeOne

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

def SignedCutGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (G : Hypermap E),
    G.PlanarBridgeless → G.PlainCubic →
      ∃ s : Site G → Bool, fitsCuts G (signLoad s)

theorem signed_cut_iff : SignedCutGoal ↔ SignGoal := by
  constructor
  · intro v E _ _ G d h
    exact (signs_iff d.planar h).mpr ((signLoad.exists_sign h d.planar).mp (v G d h))
  intro v E _ _ G d h
  exact (signLoad.exists_sign h d.planar).mpr ((signs_iff d.planar h).mp (v G d h))

theorem real_plane_of_signed_cuts (v : SignedCutGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (signed_cut_iff.mp v)

end Frontier

end Xinghan.Plane
