import FiveCuts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


variable [Fintype D]

/-- This changes the unknown part of the problem from a four-colouring
    to the absence of odd maximal lanes in a carefully chosen five-colouring.
    No condition is imposed on other five-colourings of the map. -/
def EvenFiveGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (H : Hypermap E),
  H.PlanarBridgeless → ∀ h : H.PlainCubic,
    ∃ k, Five H k ∧ EvenFive h.cubic (diff5 H k)

theorem even_five_goal : EvenFiveGoal ↔ ForestGoal := by
  constructor
  · intro solve E _ _ H hg h
    exact (spanning_iff hg.planar h).mp ((lanes_iff hg.planar h).mpr (solve H hg h))
  · intro solve E _ _ H hg h
    exact (lanes_iff hg.planar h).mp ((spanning_iff hg.planar h).mpr (solve H hg h))

theorem real_plane_of_five (solution : EvenFiveGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_forest (even_five_goal.mp solution)

/-- A non-colourable plane map would force an even number of transitions
    between blocked ends for every five-colouring and every ordering of
    its colours. This includes the case n=0 at an isolated vertex. -/
theorem bad_passage (hp : G.Planar) (h : G.PlainCubic) (bad : ¬ G.FourColorable)
    {k : D → Fifth} (hk : Five G k) :
    ∃ x y : Port G (diff5 G k), ∃ n, startPort (fiveStep h.cubic) x ∧
      startPort (fiveStep h.cubic) y ∧ Steps (fiveStep h.cubic) n x (oppositePort h.cubic y) ∧
      n % 2 = 0 := by
  by_contra no
  apply bad
  refine (lanes_iff hp h).mpr ⟨k,hk,?_⟩
  intro x y n h1 h2 t
  by_contra ne
  exact no ⟨x,y,n,h1,h2,t,by omega⟩

end Xinghan.Plane
