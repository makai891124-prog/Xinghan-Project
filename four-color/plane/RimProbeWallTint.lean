import RimProbeWallGate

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

/-- The number of proper pairs is exactly three times the number of
    single-error pairs whose first field leaves only the error on this cut. -/
theorem cutWall.votes (h : cutBound E t) (d : E.card = 3*t) (k : (cutWall E z).card = 5) :
    (legalPanel E).card = 3 * wallCount E z := by
  have q := Finset.sum_congr (s₁:=Finset.univ) rfl fun x _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl fun y _ => fieldVote.three h d k x y
  simp only [Finset.sum_add_distrib,fieldVote.second,fieldVote.third] at q
  rw [fieldVote.total,q,wallCount]
  simp only [wallErrors.flip,←Finset.mul_sum]
  ring

end Frontier

end Xinghan.Plane
