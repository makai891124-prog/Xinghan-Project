import RimProbeBoxLift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

variable [IsDomain K] [Fintype V] [Fintype I]

def markBand (m : V → ℕ) : Patched V I → ℕ :=
  Sum.elim m (fun v => centerDots 1 v.2)

def willFit (E : Finset (V × V)) (p : I → Fin 5 → V) : Prop :=
  ∀ f ∈ legalPanel E, ∀ i, rimCycleOK (f ∘ p i)

theorem bandGraph.keep (b : Hue ≃ K) (t : gateApart p) (h : willFit E p) (m : V → ℕ) :
    fieldMoment (bandGraph E p) (legalPanel (bandGraph E p)) (markBand m) b =
      fieldMoment E (legalPanel E) m b := by
  rw [bandGraph.total b t]
  unfold fieldMoment
  apply Finset.sum_congr rfl
  intro f k
  have a (i : I) : localTrace b (f ∘ p i) (insideDots (markBand m) i) = 1 :=
    (localTrace.score _ _ 1).trans (bandScore.one b (h f k i))
  simp only [a,Finset.prod_const_one,mul_one]
  rfl

theorem bandGraph.transfer (t : gateApart p) (h : willFit E p) (m : V → ℕ) :
    tipCount (bandGraph E p).toList (markBand m) % 2 = 1 ↔
      tipCount E.toList m % 2 = 1 := by
  rw [←fieldMoment.parity _ _ TwoBits.naming,←fieldMoment.parity _ _ TwoBits.naming,
    bandGraph.keep TwoBits.naming t h]
end Frontier

end Xinghan.Plane
