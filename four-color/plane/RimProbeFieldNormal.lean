import RimProbeFieldMark

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}


lemma hueMinor.denominator (z : Hue → K) (i : Hue) :
    hueMinor z i * (∏ j ∈ Finset.univ.erase i, (z i - z j)) = hueDelta z := by
  have u : (Finset.univ : Finset Hue) = {q0,q1,q2,q3} := by decide
  have e : i = q0 ∨ i = q1 ∨ i = q2 ∨ i = q3 :=
    (by decide : ∀ i : Hue, i = q0 ∨ i = q1 ∨ i = q2 ∨ i = q3) i
  unfold hueMinor
  have d : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by ext; simp
  rw [Finset.prod_filter,d,Finset.prod_filter,u]
  rcases e with rfl|rfl|rfl|rfl <;>
    simp [hueDiff,hueDelta,huePairs,q0,q1,q2,q3] <;> ring

lemma hueMinor.size (c : Hue) :
    (huePairs.filter (fun e => e.1 ≠ c ∧ e.2 ≠ c)).card = 3 :=
  (by decide : ∀ c : Hue, (huePairs.filter (fun e => e.1 ≠ c ∧ e.2 ≠ c)).card = 3) c

lemma hueDelta.shift (z : Hue → K) (t : K) :
    hueDelta (fun c => z c + t) = hueDelta z := by
  simp [hueDelta,hueDiff]

lemma hueMinor.shift (z : Hue → K) (t : K) :
    hueMinor (fun c => z c + t) = hueMinor z := by
  funext v
  simp [hueMinor,hueDiff]
end Frontier

end Xinghan.Plane
