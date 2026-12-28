import FourteenExteriorSum

/-! 每个坐标平面上的有向面积分别相抵。计算四维量时，必须使用同一份面表和同一份顶点标价。 -/

namespace Xinghan.Joint.Exterior

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

variable {J : V → Point} {X Z : Six} {P Q R : Point}

def rim (J : V → Point) (Y : Seat → V) : Six :=
  ⟨Stream.total (border Y) (Area.wedge (fun x => (J x).a) (fun x => (J x).b)),
    Stream.total (border Y) (Area.wedge (fun x => (J x).a) (fun x => (J x).c)),
    Stream.total (border Y) (Area.wedge (fun x => (J x).a) (fun x => (J x).d)),
    Stream.total (border Y) (Area.wedge (fun x => (J x).b) (fun x => (J x).c)),
    Stream.total (border Y) (Area.wedge (fun x => (J x).b) (fun x => (J x).d)),
    Stream.total (border Y) (Area.wedge (fun x => (J x).c) (fun x => (J x).d))⟩

def net (J : V → Point) (fs : List (Face V)) : Six :=
  ⟨Area.add_faces fs (Area.twice (fun x => (J x).a) (fun x => (J x).b)),
    Area.add_faces fs (Area.twice (fun x => (J x).a) (fun x => (J x).c)),
    Area.add_faces fs (Area.twice (fun x => (J x).a) (fun x => (J x).d)),
    Area.add_faces fs (Area.twice (fun x => (J x).b) (fun x => (J x).c)),
    Area.add_faces fs (Area.twice (fun x => (J x).b) (fun x => (J x).d)),
    Area.add_faces fs (Area.twice (fun x => (J x).c) (fun x => (J x).d))⟩

theorem project (J : V → Point) (f : Face V) : tile J f = net J [f] := by
  simp only [tile,net,Area.add_faces,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,Area.twice,Area.wedge,delta,minors,Six.mk.injEq]
  grind only

theorem components (J : V → Point) (fs : List (Face V)) : tiles J fs = net J fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [tiles,ih,project]
    simp only [net,plus,Area.add_faces,List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil,Int.add_zero]

theorem exterior (g : Surface G.edge Y fs) (J : V → Point) :
    tiles J fs = rim J Y := by
  rw [components]
  simp only [net,rim,← Area.sum,Surgery.side_sum g (Area.wedge_skew _ _)]

theorem from_rim (g : Surface G.edge Y fs) (J : V → Point) :
    pairs J fs = pf (rim J Y) := by rw [bill,exterior g]

end Xinghan.Joint.Exterior
