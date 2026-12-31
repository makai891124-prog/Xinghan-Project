import RimProbeWallSigns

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

/-- The sign of a switch set is its cut size modulo two. -/
def allEven (E : Finset (V × V)) (x : V → Bool) :=
  ∀ z ∈ fixedRows E x, Even (shadeCount E z)

omit [Fintype V] in
lemma shadeCount.parity (E : Finset (V × V)) (x z : V → Bool) :
    Even (shadeCount E (shadeMix x z)) ↔
      (Even (shadeCount E x) ↔ Even (shadeCount E z)) := by
  have v := cutWall.total E x z
  change shadeCount E (shadeMix x z) + shadeCount E z = _ at v
  simp only [Nat.even_iff]
  omega

omit [Fintype V] in
lemma maximalBits.even (p : maximalBits E t x) : Even (shadeCount E x) :=
  ⟨t,show shadeCount E x = t+t from Eq.trans p (two_mul t)⟩

theorem fixedRows.valid (h : cutBound E t) (d : E.card = 3*t)
    (g : edgeLegal E (shadeHue x y)) :
    allEven E x := by
  intro z k
  have b : edgeLegal E (shadeHue x (shadeMix z y)) := by
    rw [←uncovered.none,(fixedRows.keep _ _ _ _).mp k]
    exact uncovered.none.mpr g
  have i := (((h.triple d _ _).mp g).2.1).even
  have u := (((h.triple d _ _).mp b).2.1).even
  exact ((shadeCount.parity _ _ _).mp u).mpr i

end Frontier

end Xinghan.Plane
