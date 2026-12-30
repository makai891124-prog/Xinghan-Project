import RimProbeArmBound

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {E : Finset (V × V)} {v : V} {m p : V → ℕ} {b : Hue ≃ K}

def threeHere (m : V → ℕ) (v : V) := moreDots (moreDots (moreDots m v) v) v

lemma threeHere.at_root (m : V → ℕ) (v : V) : threeHere m v v = m v + 3 := by
  simp [threeHere,moreDots]

def shiftHue (b : Hue ≃ K) (a : K) (f : V → Hue) (v : V) := b.symm (b (f v) + a)

omit [IsDomain K] in
lemma shiftHue.edge (b : Hue ≃ K) (a : K) (E : Finset (V × V)) (f : V → Hue) :
    edgeReading E b (shiftHue b a f) = edgeReading E b f := by
  simp [edgeReading,shiftHue]

omit [IsDomain K] in
lemma shiftHue.inj (b : Hue ≃ K) (a : K) :
    Injective (shiftHue (V:=V) b a) := by
  intro f g w
  funext x
  exact b.injective (add_right_cancel (b.symm.injective (congrFun w x)))

lemma shiftHue.twice (b : Hue ≃ K) (a : K) (f : V → Hue) (i : V) :
    b (shiftHue b a f i)+a = b (f i) := by
  simp [shiftHue,add_assoc,huePower.plus b]

variable [Fintype V]

lemma threeHere.total (m : V → ℕ) (v : V) : (∑ i, threeHere m v i) = (∑ i, m i) + 3 := by
  simp [threeHere,moreDots.count]

omit [IsDomain K] in
lemma threeHere.spots (z : Hue → K) (f : V → Hue) (m : V → ℕ) (v : V) :
    spotReading (threeHere m v) z f = spotReading m z f * z (f v) ^ 3 := by
  simp only [threeHere,spotReading.add]
  ring
end Frontier

end Xinghan.Plane
