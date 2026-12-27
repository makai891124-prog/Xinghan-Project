import ThirteenCalibrationLeast

/-! 逐个位置比较投影前后的贡献。坍缩的面贡献零，同一位置不会被重复收费。 -/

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

theorem images_le_cost (u : unsigned cost)
    (k : ∀ t, realFace G t → regular π t → cost (mapped π t) ≤ cost t)
    (m : validFaces G ts) : ((images π ts).map cost).sum ≤ (ts.map cost).sum := by
  induction ts with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    have g := ih (fun i h => m i (List.mem_cons_of_mem _ h))
    have l : ((imageFace π t).map cost).sum ≤ cost t := by
      unfold imageFace
      split
      · rename_i r
        simpa [mapped] using k t (m _ List.mem_cons_self) r
      exact u.pos t
    unfold images at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

theorem retraction.lower (p : retraction (cut G v) fs π)
    (u : unsigned cost) (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : Surface (cut G v).edge Y ts)
    (k : ∀ t, realFace (cut G v) t → regular π t → cost (mapped π t) ≤ cost t) :
    (fs.map cost).sum ≤ (ts.map cost).sum := by
  have c := project (rim_clean w) m p.real (fun i => p.fixed _ (see_seat w q.1 i))
  exact Int.le_trans (least_cost u w q c (p.valid m)) (images_le_cost u k m.1)

end Xinghan.Joint.Calibration
