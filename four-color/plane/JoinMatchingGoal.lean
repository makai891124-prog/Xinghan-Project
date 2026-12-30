import JoinBlocks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}

variable [Fintype D]


theorem mate_iff (h : G.PlainCubic) (hp : G.Planar) :
    G.FourColorable ↔ ∃ M, Perfect G M ∧ EvenBlocks G M := by
  rw [tait_iff hp h]
  constructor
  · rintro ⟨a,t⟩
    have c := write_cover h.plain t
    exact ⟨selected a,c.matchG,(match_iff h.plain hp c.matchG).mpr ⟨_,c⟩⟩
  rintro ⟨M,p,b⟩
  obtain ⟨H,c⟩ := (match_iff h.plain hp p).mp b
  obtain ⟨z,t⟩ := c.sheet h hp
  exact ⟨_,c.tait t⟩

def MatchingGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (G : Hypermap E),
    G.PlanarBridgeless → G.PlainCubic → ∃ M, Perfect G M ∧ EvenBlocks G M

theorem matching_iff : MatchingGoal ↔ SignGoal := by
  constructor
  · intro sol E _ _ G hp h
    exact (signs_iff hp.planar h).mpr ((mate_iff h hp.planar).mpr (sol G hp h))
  intro sol E _ _ G hp h
  exact (mate_iff h hp.planar).mp ((signs_iff hp.planar h).mp (sol G hp h))

open FourColor.RealPlane

theorem real_plane_of_matching (sol : MatchingGoal) :
    ∀ m : Map, SimpleMap m → ColorableWith 4 m :=
  real_plane_of_signs (matching_iff.mp sol)

end Pairing

end Xinghan.Plane
