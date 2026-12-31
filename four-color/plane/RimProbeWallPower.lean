import RimProbeWallInner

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

def gapParts (E : Finset (V × V)) (x : V → Bool) :=
  let _ := Fintype.ofFinite (Sector (gapEdges E x))
  Fintype.card (Sector (gapEdges E x))

theorem fixedRows.power (E : Finset (V × V)) (x : V → Bool) :
    (fixedRows E x).card = 2 ^ gapParts E x := by
  let _ := Fintype.ofFinite (Sector (gapEdges E x))
  have a := Fintype.card_congr (fixedRows.chosen E x)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at a
  exact a.symm

theorem cutWall.power (h : cutBound E t) (d : E.card = 3*t) (k : (cutWall E z).card = 5) :
    (legalPanel E).card = 3 * ∑ x ∈ loneSet E z, 2 ^ gapParts E x := by
  rw [cutWall.sum h d k]
  simp only [fixedRows.power]

end Frontier

end Xinghan.Plane
