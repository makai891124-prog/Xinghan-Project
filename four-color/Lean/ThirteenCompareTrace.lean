import ThirteenCompareEntry

/-! 同一分量标记下，任何最短面表的对边出现位置数都不超过任一原表。标记完全任意。 -/

namespace Xinghan.Joint.Compare

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed FaceWeight Calibration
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

variable {P : Prop} {base : V}

theorem entry_mixed (h : ¬mixed J t) : entry J t = 0 := by
  obtain ⟨a,b,c⟩ := t
  rw [entry_eq]
  simp only [mixed] at h
  grind only

theorem entry_kept (h : keeps J π t) : entry J (mapped π t) = entry J t := by
  obtain ⟨a,b,c⟩ := t
  simp only [keeps] at h
  simp only [mapped,entry_eq,h.1,h.2.1,h.2.2]

theorem entry_bound (m : realFace G t) (d : regular (sendTo G fs J base) t) :
    entry J (mapped (sendTo G fs J base) t) ≤ entry J t := by
  by_cases k : mixed J (mapped (sendTo G fs J base) t)
  · exact Int.le_of_eq (entry_kept (send_keeps m d k))
  rw [entry_mixed k]
  exact (entry_unsigned J).pos _

theorem trace_min (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : Surface (cut G v).edge Y ts) (J : V → Prop) :
    (Interface.trace fs J).length ≤ (Interface.trace ts J).length := by
  have p := fold_real w q J (see_seat w q.1 .p)
  have h := p.lower (entry_unsigned J) w q m (fun _ => entry_bound)
  rw [entry_sum,entry_sum] at h
  omega

end Xinghan.Joint.Compare
