import RimProbeTwinPair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


theorem FiveViews.twin_balance (h : FiveViews E p y T) (i j : Fin 5) (c d : Bool) :
    2 * twinMass (viewMass T p y) i j c d =
      if c = d then ((labelsOn T p 0).card:ℤ) - bitDistance (viewMass T p y) i j
      else bitDistance (viewMass T p y) i j := by
  let M := viewMass T p y
  let F := fun β : Fin 5 → Bool => if β i = c ∧ β j = d then M β else 0
  have u (β) : F β + F (oppositeBits β) =
      if c = d then M β - M β * bitApart β i j else M β * bitApart β i j := by
    unfold F M
    rw [h.mass_symm]
    unfold bitApart oppositeBits
    cases β i <;> cases β j <;> cases c <;> cases d <;> simp
  rw [h.total,bitDistance,two_mul]
  change (∑ β, F β) + (∑ β, F β) = _
  have a := Finset.sum_congr (s₁ := Finset.univ) rfl (fun β _ => u β)
  rw [Finset.sum_add_distrib,sum_opposite F] at a
  rw [a]
  unfold M
  by_cases b : c = d
  · simp only [ite_eq_left b,Finset.sum_sub_distrib]
  simp only [ite_eq_right b]

end Frontier

end Xinghan.Plane
