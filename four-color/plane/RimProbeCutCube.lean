import RimProbeCutPalette

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

def cubeTotal (A : Finset (V → Bool)) := ∑ r, signScan A r ^ 3

theorem cubeTotal.joint (A : Finset (V → Bool)) :
    cubeTotal A = jointSize A A A * (2:ℤ)^Fintype.card V := by
  unfold cubeTotal
  rw [←signScan.triple A A A]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem cutBound.cube (h : cutBound E t) (u : E.card = 3*t) :
    cubeTotal (shadeSet E t) = (legalPanel E).card * (2:ℤ)^Fintype.card V := by
  rw [cubeTotal.joint,h.joint u]

theorem cutBound.positive (h : cutBound E t) (u : E.card = 3*t) :
    0 < cubeTotal (shadeSet E t) ↔ commonBits E t := by
  rw [h.cube u,commonBits.colour h u,←Finset.card_pos]
  have z : 0 < (2:ℤ)^Fintype.card V := by positivity
  rw [mul_pos_iff_of_pos_right z]
  omega

def CubeGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    Neighbours R → Drawn R → CoversNames R S →
    (arcPorts R S).card + 6 = 3 * Fintype.card ↥S →
    0 < cubeTotal (shadeSet (arcPorts R S) (S.card-2))

theorem cube_goal_iff : CubeGoal ↔ ThreeCutsGoal := by
  constructor
  · intro v V _ R S g h u w
    obtain ⟨r,s⟩ := arcPorts.full_bound g h u w
    exact (r.positive s).mp (v R S g h u w)
  intro v V _ R S g h u w
  obtain ⟨r,s⟩ := arcPorts.full_bound g h u w
  exact (r.positive s).mpr (v R S g h u w)

theorem real_plane_of_cube (v : CubeGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_three_cuts (cube_goal_iff.mp v)
end Frontier

end Xinghan.Plane
