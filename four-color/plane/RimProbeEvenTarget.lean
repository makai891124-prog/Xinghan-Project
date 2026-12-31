import RimProbeEvenMass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

omit [Fintype V] in
theorem arcPorts.loop_minus (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) :
    loopValue (arcPorts R S) (S.card-2) (-1) = (legalPanel (arcPorts R S)).card :=
  (loopValue.minus _ _).trans (arcPorts.trace g h s d)

omit [Fintype V] in
theorem arcPorts.loop_cube (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) :
    let E := arcPorts R S
    let t := S.card-2
    cubeTotal (shadeSet E t) = loopValue E t (-1) * (2:ℤ)^S.card := by
  obtain ⟨q,u⟩ := arcPorts.full_bound g h s d
  dsimp only
  rw [q.cube u,arcPorts.loop_minus g h s d,Fintype.card_coe]

def LoopMinusGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    Neighbours R → Drawn R → CoversNames R S →
    (arcPorts R S).card + 6 = 3 * Fintype.card ↥S →
      0 < loopValue (arcPorts R S) (S.card-2) (-1)

theorem loop_minus_iff : LoopMinusGoal ↔ SignGoal := by
  rw [←even_region_iff]
  unfold LoopMinusGoal EvenRegionGoal
  simp only [loopValue.minus,evenTrace.positive]

theorem real_plane_of_loop_minus (a : LoopMinusGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (loop_minus_iff.mp a)

end Frontier

end Xinghan.Plane
