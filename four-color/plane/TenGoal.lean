import ShortLong

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


def ShortGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (H : Hypermap E),
  H.PlanarBridgeless → H.PlainCubic →
    ∃ k s, Five H k ∧ SplitShort H (diff5 H k) s

def ClockGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (H : Hypermap E),
  H.PlanarBridgeless → H.PlainCubic → ∃ k, ClockFace H 10 k

theorem short_goal : ShortGoal ↔ ForestGoal := by
  constructor
  · intro solve E _ _ H hg h
    exact (spanning_iff hg.planar h).mp ((split_short_iff hg.planar h).mpr (solve H hg h))
  · intro solve E _ _ H hg h
    exact (split_short_iff hg.planar h).mp ((spanning_iff hg.planar h).mpr (solve H hg h))

theorem clock_goal : ClockGoal ↔ ShortGoal := by
  constructor
  · intro solve E _ _ H hg h
    obtain ⟨k,hk⟩ := solve H hg h
    exact ⟨_,_,ten_split hk⟩
  · intro solve E _ _ H hg h
    obtain ⟨k,s,hk,hs⟩ := solve H hg h
    exact ⟨_,ten_join hk hs⟩

theorem real_plane_of_clock (solution : ClockGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_forest (short_goal.mp (clock_goal.mp solution))

variable [Fintype D]

theorem bad_long (hp : G.Planar) (h : G.PlainCubic) (bad : ¬ G.FourColorable)
    {k : D → Fifth} (hk : Five G k) :
    ∃ x y : Port G (diff5 G k), ∃ n, startPort (fiveStep h.cubic) x ∧
      startPort (fiveStep h.cubic) y ∧ Steps (fiveStep h.cubic) n x (oppositePort h.cubic y) ∧
      Long5 (diff5 G k y.val) ∧ n % 2 = 0 := by
  by_contra no
  apply bad
  apply long_colour hp h (flow_gradient h hk)
  intro x y n h1 h2 t hl
  by_contra ne
  exact no ⟨x,y,n,h1,h2,t,hl,by omega⟩

end Xinghan.Plane
