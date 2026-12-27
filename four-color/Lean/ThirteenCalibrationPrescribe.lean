import ThirteenCalibrationAdjust

/-! 最短表的每一个面可以单独指定整数，逐面还原一个共同的反对称边函数。 -/

namespace Xinghan.Joint.Calibration

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed FaceWeight
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

variable {t t' : Face V} {π : V → V}

variable {cost : Face V → Int} {ts : List (Face V)}

theorem prescribe {G : Graph V} {fs : List (Face V)}
    (v : validFaces G fs) (p : minimalFlow fs) (nd : (fs.flatMap sides).Nodup)
    (cost : Face V → Int) : ∃ W, prices fs cost W := by
  by_cases e : fs = []
  · subst fs
    exact ⟨fun _ _ => 0,fun _ _ => by simp,fun _ m => (List.not_mem_nil m).elim⟩
  obtain ⟨x,y,h⟩ := open_flow p e
  obtain ⟨t,l,m⟩ := List.mem_flatMap.mp (positive_mem h)
  have n := no_return nd h
  obtain ⟨W,k⟩ := prescribe (v.rest_ok n) (filter_minimal p _)
    (nd.sublist (filtered_sides _ _)) cost
  exact ⟨_,reprice v nd l m n k⟩
termination_by fs.length
decreasing_by
  have := rest_length nd (positive_mem h)
  omega

theorem calibrate (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (cost : Face V → Int) : ∃ W, prices fs cost W :=
  prescribe (G := cut G v) q.1.1 (minimalFlow.of_min q (rim_clean w)) (sides_once w q) cost

theorem prices.sum (p : prices fs cost W) :
    total (fs.flatMap sides) W = (fs.map cost).sum := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    rw [List.flatMap_cons,total_append,p.2 _ List.mem_cons_self,
      ih ⟨p.1,fun _ m => p.2 _ (List.mem_cons_of_mem _ m)⟩,List.map_cons,List.sum_cons]

end Xinghan.Joint.Calibration
