import RimProbeWallCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

theorem maximalBits.wall (h : cutBound E t) (p : maximalBits E t x) (z : V → Bool) :
    2*(interiorCut E x z).card ≤ (cutWall E z).card := by
  have a := cutWall.total E x z
  have s := h (shadeMix x z)
  rw [show shadeCount E x = 2*t from p] at a
  omega

theorem maximalBits.not_twice (p : maximalBits E t x) (q : maximalBits E t (shadeMix x z))
    (f : Odd (cutWall E z).card) : False := by
  have a := cutWall.total E x z
  obtain ⟨k,d⟩ := f
  unfold maximalBits at *
  omega

lemma cutWall.restrict (h : edgeLegal E f) (z : V → Bool) :
    edgeLegal (cutWall E z) f := fun e k => h e (cutWall.mem.mp k).1

theorem cutWall.partition (h : edgeLegal E (shadeHue x y)) (z : V → Bool) :
    (interiorCut E x z).card + (interiorCut E y z).card +
      (interiorCut E (shadeMix x y) z).card = (cutWall E z).card := by
  have a := shadeMix.total (cutWall E z) x y
  rw [badShade.none.mpr (cutWall.restrict h z)] at a
  have l := shadeCount.both (cutWall E z) x
  have b := shadeCount.both (cutWall E z) y
  have d := shadeCount.both (cutWall E z) (shadeMix x y)
  simp only [cutWall.gap] at l b d
  omega

end Frontier

end Xinghan.Plane
