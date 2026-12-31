import RimProbeCutKey

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

theorem signScan.near (d : E.card = 3*t) (r : V → Bool) :
    (∑ e ∈ E, signScan (shadeSet E t) (shadeMix r (shadeKey e))) =
      -(t:ℤ)*signScan (shadeSet E t) r := by
  unfold signScan
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x a
  have k : shadeCount E x = 2*t := shadeSet.mem.mp a
  simp only [signRow.add,←Finset.mul_sum,signRow.near,d,k]
  push_cast
  ring

theorem signScan.around (d : E.card = 3*t) (r : V → Bool) :
    (∑ e ∈ E, signScan (shadeSet E t) (shadeMix r (shadeKey e)) *
      signScan (shadeSet E t) r ^ 2) =
      -(t:ℤ)*signScan (shadeSet E t) r ^ 3 := by
  rw [←Finset.sum_mul,signScan.near d]
  ring
end Frontier

end Xinghan.Plane
