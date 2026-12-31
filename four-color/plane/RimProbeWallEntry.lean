import RimProbeWallThree

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

/-- A pair is counted only if both bits together distinguish every edge. -/
def fieldVote (E : Finset (V × V)) (x y : V → Bool) : ℕ :=
  if edgeLegal E (shadeHue x y) then 1 else 0

def wallVote (E : Finset (V × V)) (z x : V → Bool) : ℕ :=
  if loneGap E z x then 1 else 0

lemma fieldVote.symm (E : Finset (V × V)) (x y : V → Bool) :
    fieldVote E x y = fieldVote E y x := by
  simp only [fieldVote,←uncovered.none,uncovered.symm E y x]

lemma fieldVote.mix (E : Finset (V × V)) (x y : V → Bool) :
    fieldVote E (shadeMix x y) y = fieldVote E x y := by
  have p : shadeMix x y = shadeMix y x := funext fun _ => Bool.xor_comm _ _
  rw [p,fieldVote.symm E x y]
  simp only [fieldVote,←uncovered.none,uncovered.mix]

lemma fieldVote.three (h : cutBound E t) (d : E.card = 3*t) (k : (cutWall E z).card = 5)
    (x y : V → Bool) :
    fieldVote E x y = wallVote E z x * fieldVote E x y +
      wallVote E z y * fieldVote E x y +
      wallVote E z (shadeMix x y) * fieldVote E x y := by
  rw [←add_mul,←add_mul]
  by_cases p : edgeLegal E (shadeHue x y)
  · rw [show wallVote E z x + wallVote E z y + wallVote E z (shadeMix x y) = 1 from
          cutWall.one h d k p,one_mul]
  simp [fieldVote,p]

end Frontier

end Xinghan.Plane
