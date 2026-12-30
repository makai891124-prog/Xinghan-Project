import RimProbeArmMove

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K] {r s t u v x y z : K}

lemma armFlow.single (b : Hue ≃ K) (a x l r y z i j k m n : K) (t : x ≠ l) :
    Box2.loop (spokeBox a x z i) ((spokeData x l 0).times (spokeBox x l z j))
      (spokeBox l r z k) (spokeBox r y z m) (spokeBox y a z n) =
      j * bandRow a x l r y z i j k m n := by
  have := huePower.char b
  rw [spokeBox.move b t]
  simp only [spokeBox,barBox.loop,bandRow]
  have h (x y w : K) : x+w+(y+w) = x+y := by grind
  simp only [h]
  ac_rfl

theorem armFlow.expand (b : Hue ≃ K) (a x l r y z : K) (t : x ≠ l) :
    armFlow a x l r y z =
      ∑ i, ∑ j, ∑ k, ∑ m, ∑ n,
        b j * bandRow a x l r y z (b i) (b j) (b k) (b m) (b n) := by
  unfold armFlow
  rw [←spokeBox.total b a x z,←spokeBox.total b x l z,←spokeBox.total b l r z,
    ←spokeBox.total b r y z,←spokeBox.total b y a z]
  rw [Box2.right_total,Box2.loop_total]
  simp only [armFlow.single b _ _ _ _ _ _ _ _ _ _ _ t]
end Frontier

end Xinghan.Plane
