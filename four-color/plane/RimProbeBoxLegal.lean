import RimProbeBoxScore

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

def beadRow (i j k l m : Hue) : Fin 5 → Hue :=
  fun r => if r = 0 then i else if r = 1 then j else if r = 2 then k else if r = 3 then l else m

def bandOK (w r : Fin 5 → Hue) (z : Hue) : Prop :=
  rimCycleOK r ∧ ∀ i, r i ≠ w i ∧ r i ≠ w (i+1) ∧ r i ≠ z

variable [IsDomain K]

lemma spokeWeight.legal (b : Hue ≃ K) (u v z t : Hue) :
    spokeWeight (b u) (b v) (b z) (b t) ≠ 0 ↔ t ≠ u ∧ t ≠ v ∧ t ≠ z := by
  simp only [spokeWeight,mul_ne_zero_iff,←huePower.minus b,sub_ne_zero,
    ne_eq,b.injective.eq_iff,and_assoc]

lemma five_all (P : Fin 5 → Prop)
    (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4) : ∀ i, P i := by
  intro i
  have w : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 :=
    (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i
  rcases w with rfl|rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  exact h.2.2.2.2
end Frontier

end Xinghan.Plane
