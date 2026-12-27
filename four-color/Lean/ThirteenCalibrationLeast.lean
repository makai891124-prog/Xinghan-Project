import ThirteenCalibrationRead

/-! 任意对称非负面权重在固定可见部分的所有同界面表上都由最短表同时取到下界。 -/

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

theorem prices.total_le (p : prices fs cost W) (u : unsigned cost)
    (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : validFaces (cut (reduced G v fs) v) ts) :
    total (ts.flatMap sides) W ≤ (ts.map cost).sum := by
  induction ts with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    have h := p.bound u w q (m t List.mem_cons_self)
    have b := ih (fun i r => m i (List.mem_cons_of_mem _ r))
    rw [List.flatMap_cons,total_append,List.map_cons,List.sum_cons]
    omega

theorem least_cost (u : unsigned cost) (w : Fixed.Wheel G v Y)
    (q : Surgery.minimum (cut G v) Y fs)
    (m : Surface (cut G v).edge Y ts) (ok : validFaces (cut (reduced G v fs) v) ts) :
    (fs.map cost).sum ≤ (ts.map cost).sum := by
  obtain ⟨W,p⟩ := calibrate w q cost
  have h := p.total_le u w q ok
  rw [←p.sum,side_sum q.1 p.1,←side_sum m p.1]
  exact h

def mapped (π : V → V) (t : Face V) : Face V := (π t.1,π t.2.1,π t.2.2)

structure retraction (G : Graph V) (fs : List (Face V)) (π : V → V) : Prop where
  fixed : ∀ i, Seen fs i → π i = i
  lands : ∀ i, Seen fs (π i)
  real : respects G π

theorem retraction.valid (p : retraction (cut G v) fs π)
    (m : Surface (cut G v).edge Y ts) :
    validFaces (cut (reduced G v fs) v) (images π ts) := by
  intro i h
  obtain ⟨a,b,c⟩ := real_image p.real m.1 _ h
  obtain ⟨t,k,l⟩ := List.mem_flatMap.mp h
  unfold imageFace at l
  split at l
  · obtain rfl := List.mem_singleton.mp l
    exact ⟨reduced_edge.mpr ⟨a,p.lands _,p.lands _⟩,reduced_edge.mpr ⟨b,p.lands _,p.lands _⟩,
      reduced_edge.mpr ⟨c,p.lands _,p.lands _⟩⟩
  exact (List.not_mem_nil l).elim

end Xinghan.Joint.Calibration
