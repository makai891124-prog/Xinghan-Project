import RimProbeBoxProduct

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

def bandPainting :
    ((V → Hue) × (I → InSpot → Hue)) ≃ (Patched V I → Hue) where
  toFun t := joinBandCol t.1 t.2
  invFun a := (fun v => a (.inl v),fun i v => a (.inr (i,v)))
  left_inv _ := rfl
  right_inv a := by
    funext v
    cases v <;> rfl

def localTrace (b : Hue ≃ K) (w : Fin 5 → Hue) (m : InSpot → ℕ) :=
  ∑ a, spotReading m b a * bandReading b w a

variable [IsDomain K] [Fintype V] [Fintype I]

lemma bandGraph.factor (b : Hue ≃ K) (t : gateApart p)
    (E : Finset (V × V)) (f : V → Hue) (m : Patched V I → ℕ) :
    (∑ a, spotReading m b (joinBandCol f a) *
      edgeReading (bandGraph E p) b (joinBandCol f a)) =
      (spotReading (outsideDots m) b f * edgeReading E b f) *
      ∏ i, localTrace b (f ∘ p i) (insideDots m i) := by
  unfold localTrace
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [bandGraph.read b t,bandGraph.spots,Finset.prod_mul_distrib]
  ac_rfl
end Frontier

end Xinghan.Plane
