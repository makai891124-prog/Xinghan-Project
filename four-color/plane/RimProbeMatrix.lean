import RimProbeCriterion

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}

def window (x y : Hue) := six q0 q1 x q1 q0 y

def alternateSum (W : Hue → Hue → ℤ) : ℤ :=
  (W q0 q1 - W q0 q2 + W q0 q3) -
  (W q2 q1 - W q2 q2 + W q2 q3) +
  (W q3 q1 - W q3 q2 + W q3 q3)

def windowCounts (u : Fin 6 → V) (T : Tables V) (x y : Hue) := weightAt u T (window x y)

lemma Patch.window_eq (h : Patch E u T) {x y : Hue} (b : x ≠ q1) (c : y ≠ q0) :
    windowCounts u T x y = (↑(shared (window x y)) - 2) * scale u T :=
  h.intersection ⟨show q0 ≠ q1 by decide,b.symm,b,show q1 ≠ q0 by decide,c.symm,c⟩

theorem Patch.signed_window (h : Patch E u T) :
    alternateSum (windowCounts u T) = -2 * scale u T := by
  have e01 := h.window_eq (x:=q0) (y:=q1) (by decide) (by decide)
  have e02 := h.window_eq (x:=q0) (y:=q2) (by decide) (by decide)
  have e03 := h.window_eq (x:=q0) (y:=q3) (by decide) (by decide)
  have e21 := h.window_eq (x:=q2) (y:=q1) (by decide) (by decide)
  have e22 := h.window_eq (x:=q2) (y:=q2) (by decide) (by decide)
  have e23 := h.window_eq (x:=q2) (y:=q3) (by decide) (by decide)
  have e31 := h.window_eq (x:=q3) (y:=q1) (by decide) (by decide)
  have e32 := h.window_eq (x:=q3) (y:=q2) (by decide) (by decide)
  have e33 := h.window_eq (x:=q3) (y:=q3) (by decide) (by decide)
  unfold alternateSum
  rw [e01,e02,e03,e21,e22,e23,e31,e32,e33]
  change ((2:ℤ)-2)*scale u T - (3-2)*scale u T + (3-2)*scale u T -
    ((3-2)*scale u T - (3-2)*scale u T + (4-2)*scale u T) +
    ((3-2)*scale u T - (4-2)*scale u T + (3-2)*scale u T) = _
  ring

theorem Patch.negative_window (h : Patch E u T) (b : T.Nonempty) :
    alternateSum (windowCounts u T) < 0 := by
  rw [h.signed_window]
  have e := h.positive b
  omega

theorem Patch.twin (h : Patch E u T) (b : T.Nonempty) :
    ∃ f ∈ T, f ∘ u = window q2 q2 :=
  (h.characterize b _).mpr
    ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide⟩

end Frontier

end Xinghan.Plane
