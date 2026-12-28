import FourteenAreaChart

/-! 五圈有向面积的两倍。只用相同顶点的两列读数，不需要平面坐标。 -/

namespace Xinghan.Joint.Area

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}
open Xinghan.Joint.CutPath
open Xinghan.Joint.HiddenAxis
variable {H₁ : V → V → Prop}

def wedge (p q : V → Int) (x y : V) := p x * q y - p y * q x

def twice (p q : V → Int) (x y z : V) :=
  wedge p q x y + wedge p q y z + wedge p q z x

def add_faces (fs : List (Face V)) (B : V → V → V → Int) :=
  (fs.map fun f => B f.1 f.2.1 f.2.2).sum

theorem at_border (Y : Seat → V) (W : V → V → Int) (o : Seat) :
    total (border Y) W = W (Y o) (Y (next o)) +
      W (Y (next o)) (Y (next (next o))) +
      W (Y (next (next o))) (Y (next (next (next o)))) +
      W (Y (next (next (next o)))) (Y (back o)) + W (Y (back o)) (Y o) := by
  cases o <;> simp only [total,border,back,next,atSeat,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil] <;> omega

theorem chart.area (e : chart G Y o p q F H₁) : total (border Y) (wedge p q) = -2 := by
  obtain ⟨a,b,c,d,t⟩ := e.base
  obtain ⟨h,i,j,k,l⟩ := e.tall
  rw [at_border Y _ o]
  simp only [back,atSeat,wedge,a,b,c,d,t,h,i,j,k,l]
  rfl

theorem wedge_skew (p q : V → Int) : Crossing.skew (wedge p q) := by
  intro x y
  unfold wedge
  omega

theorem sum (p q : V → Int) (fs : List (Face V)) :
    total (fs.flatMap sides) (wedge p q) = add_faces fs (twice p q) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨x,y,z⟩ := f
    rw [List.flatMap_cons,total_append,ih]
    simp only [add_faces,List.map_cons,List.sum_cons,twice,sides,total_cons]
    change _ + (_ + (_ + 0)) + _ = _
    omega

theorem net (m : Completion.scene G s v Y fs) (e : chart (cut G v) Y o p q F H₁) :
    add_faces fs (twice p q) = -2 := by
  rw [← sum,Surgery.side_sum m.shortest.1 (wedge_skew _ _),e.area]

theorem rotated (p q : V → Int) (x y z : V) : twice p q x y z = twice p q y z x := by
  unfold twice
  omega

theorem formula (p q : V → Int) (x y z : V) :
    twice p q x y z =
      (p y - p x)*(q z - q x) - (p z - p x)*(q y - q x) := by
  unfold twice wedge
  grind only

end Xinghan.Joint.Area
