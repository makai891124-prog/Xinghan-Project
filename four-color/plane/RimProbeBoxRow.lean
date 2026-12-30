import RimProbeBoxLead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

def bandRow (a c d e f z r s t u v : K) :=
  spokeWeight a c z r * spokeWeight c d z s * (r+s) * spokeWeight d e z t * (s+t) *
  spokeWeight e f z u * (t+u) * spokeWeight f a z v * (u+v) * (v+r)

lemma bandRow.loop [CharP K 2] (a c d e f z r s t u v : K) :
    Box2.loop (spokeBox a c z r) (spokeBox c d z s) (spokeBox d e z t)
      (spokeBox e f z u) (spokeBox f a z v) = bandRow a c d e f z r s t u v := by
  simp only [spokeBox,barBox.loop,bandRow]
  have h (x y w : K) : x+w+(y+w) = x+y := by grind
  simp only [h]

theorem bandRow.total [IsDomain K] (b : Hue ≃ K) (a c d e f z : K) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, bandRow a c d e f z (b i) (b j) (b k) (b l) (b m)) =
    bandTrace a c d e f z := by
  have := huePower.char b
  unfold bandTrace
  rw [←spokeBox.total b,←spokeBox.total b,←spokeBox.total b,←spokeBox.total b,←spokeBox.total b]
  rw [Box2.loop_total]
  simp only [bandRow.loop]
end Frontier

end Xinghan.Plane
