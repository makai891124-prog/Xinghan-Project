import RimProbeStarTest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

def sideHue (i : Fin 5) (b : Bool) : Hue :=
  if b then five_vals q3 q1 q3 q1 q2 i else five_vals q2 q3 q1 q2 q0 i

def backName : Hue ≃ Hue :=
  (perm6 q3 q0 q1 q2 (palette q1 q2 q3 q0) ⟨rfl,rfl,rfl,rfl⟩)

lemma sideHue_cover : ∀ (i : Fin 5) (c : Hue), c ≠ lockB i → c ≠ lockB (i+1) →
    ∃ b, sideHue i b = c := by
  decide

lemma sideHue_inj : ∀ i a b, sideHue i a = sideHue i b → a = b := by
  decide

lemma sideHue_flip : ∀ i b, edgeFlip lockB i (sideHue i b) = sideHue i (!b) := by
  decide

lemma sideHue_turn : ∀ i b,
    backName (rotateLeg0 (2+i) (sideHue (2+i) b)) = sideHue i (!b) := by
  decide

lemma backName_turn : ∀ i, backName ((five_vals q1 q0 q2 q1 q3) (2+i)) = lockB i := by
  decide

end Frontier

end Xinghan.Plane
