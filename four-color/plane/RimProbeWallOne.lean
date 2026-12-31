import RimProbeWallBest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

def loneGap (E : Finset (V × V)) (z x : V → Bool) : Prop :=
  (interiorCut E x z).card = 1

/-- With any five-edge cut, exactly one of the three fields in a proper
    pair leaves a single unseparated edge on the cut. -/
theorem cutWall.one (h : cutBound E t) (d : E.card = 3*t) (k : (cutWall E z).card = 5)
    (p : edgeLegal E (shadeHue x y)) :
    (if loneGap E z x then 1 else 0) + (if loneGap E z y then 1 else 0) +
      (if loneGap E z (shadeMix x y) then 1 else 0) = (1:ℕ) := by
  obtain ⟨i,j,v⟩ := (h.triple d _ _).mp p
  have a := i.wall h z
  have b := j.wall h z
  have c := v.wall h z
  have e := cutWall.partition p z
  rw [k] at a b c e
  unfold loneGap
  split_ifs <;> omega

end Frontier

end Xinghan.Plane
