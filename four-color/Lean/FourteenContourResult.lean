import FourteenContourLoop

/-! 同一标架旋转与边走边换标架需要分别计算。后者多出一个可测的校正项。 -/

namespace Xinghan.Joint.Contour

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

open OriginPlane (area along norm)
variable {xs : List Point}

theorem stretch (b p : Point) (xs : List Point) :
    scan area (along b p) (xs.map (along b)) = norm b * scan area p xs := by
  induction xs generalizing p with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [List.map_cons,scan,scan,ih,(OriginPlane.right_angle _ _ _).2,Int.mul_add]

theorem rotated (b o p : Point) (xs : List Point) :
    loop (strip o) (along b p) (xs.map (along b)) = norm b * loop area p xs := by
  rw [(translate _ _ _).1]
  simpa only [loop,List.map_append,List.map_cons,List.map_nil] using stretch b p (xs ++ [p])

def drift (O : Point → Point) (x y : Point) := -2*(O x).1*(y.2-x.2)
def varying (O : Point → Point) (x y : Point) := strip (O x) x y

theorem variation (O : Point → Point) (x y : Point) :
    varying O x y = area x y + drift O x y + diff product x y := by
  simp only [varying,strip,drift,diff,product,area]
  grind only

theorem correction (O : Point → Point) (p : Point) (xs : List Point) :
    loop (varying O) p xs = loop area p xs + loop (drift O) p xs := by
  have a : varying O = fun x y => (area x y + drift O x y) + diff product x y :=
    funext fun x => funext fun y => variation _ x y
  rw [a,exact_add (fun x y => area x y + drift O x y) product,loop,linear]
  rfl

theorem moving_example : loop (varying id) (0,0) [(4,0),(0,3)] = -12 := by rfl

end Xinghan.Joint.Contour
