import RimProbeBoxPortMap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I W K : Type} [CommRing K] [IsDomain K]
variable {s : I → I} {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {D : Finset (W × W)} {b : Hue ≃ K}
variable {g : V ≃ W}

theorem wallMap.edges (h : wallMap E D g) (b : Hue ≃ K) (a : W → Hue) :
    edgeReading D b a = edgeReading E b (a ∘ g) := by
  unfold edgeReading
  conv => lhs; rw [←h.image,Finset.prod_image h.inj]
  apply Finset.prod_congr rfl
  intro i _
  unfold nextPort
  split <;> simp [huePower.minus b,add_comm]

variable [Fintype V] [Fintype W]

theorem wallMap.signals (h : wallMap E D g) (b : Hue ≃ K) (m : W → ℕ) :
    fieldMoment D (legalPanel D) m b =
      fieldMoment E (legalPanel E) (m ∘ g) b := by
  rw [fieldMoment.every,fieldMoment.every]
  let f := Equiv.arrowCongr g.symm (Equiv.refl Hue)
  apply Fintype.sum_equiv f
  intro a
  rw [h.edges]
  have d : spotReading m b a = spotReading (m ∘ g) b (a ∘ g) := by
    unfold spotReading
    symm
    exact Fintype.prod_equiv g _ _ (fun _ => rfl)
  rw [d]
  rfl

theorem wallMap.tips (h : wallMap E D g) (m : W → ℕ) :
    tipCount D.toList m % 2 = 1 ↔ tipCount E.toList (m ∘ g) % 2 = 1 := by
  rw [←fieldMoment.parity _ _ TwoBits.naming,←fieldMoment.parity _ _ TwoBits.naming,h.signals]
end Frontier

end Xinghan.Plane
