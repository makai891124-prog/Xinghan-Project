import RimProbeArmUnit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K I : Type} [CommRing K] [IsDomain K]
variable {s : I → I}

def beltNeed (k : ℕ) := 3+3*((k+2)/3)

theorem aroundBelt.witness (n : ℕ) :
    ∃ m : necklace n → ℕ, tipCount (aroundBelt n).toList m % 2 = 1 ∧
      (∑ v, m v) = beltNeed (n+3) ∧ ∀ v, m v ≤ 3 := by
  let s := fun i : Fin (n+3) => i+1
  have o : Surjective s := fun x => ⟨x-1,sub_add_cancel x 1⟩
  have t : 0 < Fintype.card (Fin (n+3)) := by rw [Fintype.card_fin]; omega
  have k := beltAssembly.unit TwoBits.naming s o t
  rw [Fintype.card_fin] at k
  obtain ⟨u,_,v⟩ := gapThree.join (n+3) (by omega)
  refine ⟨sideMark (gapThree (n+3)),?_,?_,sideMark.small _ u⟩
  · apply (fieldMoment.parity _ _ TwoBits.naming).mp
    exact ne_zero_of_eq_one k
  rw [sideMark.count,Fintype.card_fin,beltNeed]
  omega
end Frontier

end Xinghan.Plane
