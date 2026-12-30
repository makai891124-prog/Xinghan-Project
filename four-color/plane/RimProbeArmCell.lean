import RimProbeArmFold

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K] {r s t u v x y z : K}

def rowEdge (a h x l r y d : K) :=
  (a+x)*(x+l)*(l+r)*(r+y)*(r+d)*(l+h)*(r+h)

def rowTest (a x l r y : K) :=
  if r = a then (x+l)*(a+y)^2 else 0

def rowOut (a x l : K) := (a+x)^3*(a+l)

def rowIn (a h x l r : K) :=
  if r = a then (a+x)*(x+l)^2*(l+a)*(l+h)*(a+h) else 0

omit [IsDomain K] in
theorem rowEdge.cut (a h x l r y d : K) :
    rowEdge a h x l r y d * rowTest a x l r y =
    rowIn a h x l r * rowOut a y d := by
  unfold rowEdge rowTest rowIn rowOut
  split
  next t => subst r; ring
  simp

def oneRow (a h x l r : K) :=
  if r = a then (a+x)^3*(x+l)*(a+l)*(l+h)*(a+h) else 0

lemma huePower.reduce (b : Hue ≃ K) (a x l : K) :
    (a+x)*(x+l)*(l+a)*(a+x)^3*(a+l) = (a+x)^3*(a+l) ∨ x = l := by
  by_cases k : x = l
  · exact .inr k
  left
  by_cases t : a = x
  · simp [t,huePower.plus b]
  by_cases y : a = l
  · simp [y,huePower.plus b]
  have v : (a+x)*(x+l)*(l+a) = 1 := by
    have d := huePower.triangle b ((huePower.add_ne b).mpr t)
      ((huePower.add_ne b).mpr k) (show a+x ≠ x+l by
        rw [add_comm x l]; exact fun u => y (add_right_cancel u))
    rw [show a+x+(x+l) = l+a by rw [add_assoc,←add_assoc x,huePower.plus b,zero_add,add_comm]] at d
    exact d
  rw [v,one_mul]
end Frontier

end Xinghan.Plane
