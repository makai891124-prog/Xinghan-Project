import FourteenRotatingFieldResult

/-! 把每条边的有向贡献按行走顺序相加。精确差分自动闭合，面积项在同一原点下才可直接相加。 -/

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

def scan (W : Point → Point → Int) (p : Point) : List Point → Int
  | [] => 0
  | q :: xs => W p q + scan W q xs

def loop (W : Point → Point → Int) (p : Point) (xs : List Point) := scan W p (xs ++ [p])

def diff (F : Point → Int) (p q : Point) := F q - F p

def strip (o p q : Point) :=
  ((p.1 - o.1) + (q.1 - o.1)) * ((q.2 - o.2) - (p.2 - o.2))

def cross (o p q : Point) := area (shift o p) (shift o q)

def product (p : Point) := p.1 * p.2

theorem cancel_line (F : Point → Int) (p q : Point) (xs : List Point) :
    scan (diff F) p (xs ++ [q]) = F q - F p := by
  induction xs generalizing p with
  | nil => simp [scan,diff]
  | cons x xs ih =>
    rw [List.cons_append,scan,ih,diff]
    omega

theorem zero (F : Point → Int) (p : Point) (xs : List Point) : loop (diff F) p xs = 0 := by
  rw [loop,cancel_line,Int.sub_self]

theorem elementary (o p q : Point) :
    strip o p q = area p q + diff (fun u => product u - 2*o.1*u.2) p q ∧
    cross o p q = area p q + diff (fun u => area u o) p q := by
  simp only [strip,product,cross,diff,area,shift]
  constructor <;> grind only

theorem linear (W U : Point → Point → Int) (p : Point) (xs : List Point) :
    scan (fun x y => W x y + U x y) p xs = scan W p xs + scan U p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [scan,ih]
    omega

theorem exact_add (W : Point → Point → Int) (F : Point → Int)
    (p : Point) (xs : List Point) :
    loop (fun x y => W x y + diff F x y) p xs = loop W p xs := by
  rw [loop,linear,cancel_line,Int.sub_self,Int.add_zero]
  rfl

theorem translate (o p : Point) (xs : List Point) :
    loop (strip o) p xs = loop area p xs ∧ loop (cross o) p xs = loop area p xs := by
  constructor
  · rw [show strip o = fun x y => area x y + diff (fun u => product u - 2*o.1*u.2) x y
        from funext fun x => funext fun y => (elementary o x y).1,exact_add]
  rw [show cross o = fun x y => area x y + diff (fun u => area u o) x y
        from funext fun x => funext fun y => (elementary o x y).2,exact_add]

theorem same (o b p : Point) (xs : List Point) :
    loop (strip o) p xs = loop (strip b) p xs :=
  (translate _ _ _).1.trans (translate _ _ _).1.symm

theorem example_area (o : Point) :
    loop (strip o) (0,0) [(4,0),(0,3)] = 12 := by
  rw [(translate _ _ _).1]
  rfl

end Xinghan.Joint.Contour
