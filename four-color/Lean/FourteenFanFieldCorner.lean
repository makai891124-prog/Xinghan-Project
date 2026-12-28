import FourteenGaugeResult

/-! 绕一顶点沿相邻三角面的对边累计读数。内部会相消，外圈只剩从后继到前驱的差。 -/

namespace Xinghan.Joint.FanField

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


def back (o : Seat) := Shadow.atSeat o .t

def gradient (p : V → Int) (x y : V) := p y - p x

noncomputable def incidence (x : V) (p : V → Int) (a b : V) :=
  (if b = x then p a else 0) - (if a = x then p b else 0)

theorem corner_sum (x : V) (p : V → Int) (f : Face V) :
    total (around x f) (gradient p) = total (sides f) (incidence x p) := by
  obtain ⟨a,b,c⟩ := f
  simp only [around,total_append,trace_sum,gradient,sides,total_cons,incidence]
  change _ = _ + (_ + (_ + 0))
  grind only

theorem fan_sum (m : Surface G.edge Y fs) (x : V) (p : V → Int) :
    total (linkTable fs x) (gradient p) = total (border Y) (incidence x p) := by
  rw [← Surgery.side_sum m (show Crossing.skew (incidence x p) from by
    intro a b; unfold incidence; omega)]
  clear m
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [table_cons,total_append,List.flatMap_cons,total_append,corner_sum,ih]

theorem inside_sum (m : Surface G.edge Y fs) (n : ∀ o, Y o ≠ x) (p : V → Int) :
    total (linkTable fs x) (gradient p) = 0 := by
  rw [fan_sum m]
  simp [border,total,incidence,n]

theorem outside_sum (m : Surface (cut G v).edge Y fs) (w : Fixed.Wheel G v Y)
    (o : Seat) (p : V → Int) :
    total (linkTable fs (Y o)) (gradient p) = p (Y (back o)) - p (Y (Shadow.next o)) := by
  rw [fan_sum m]
  have d := w.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at d
  cases o <;> simp only [back,Shadow.next,Shadow.atSeat,border,total,incidence,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> grind only

end Xinghan.Joint.FanField
