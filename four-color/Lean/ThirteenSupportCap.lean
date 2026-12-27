import ThirteenSupportPath

/-! 在外沿补入一个辅助三角形。旧五圈的两条边被压入内部，四席成为新边界。 -/

namespace Xinghan.Joint.Support

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface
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

open Xinghan.Shadow.Seat

def cap (Y : Seat → V) (fs : List (Face V)) : List (Face V) :=
  (Y p,Y t,Y .s) :: fs

def rim4 (Y : Seat → V) : List (Edge V) :=
  [(Y p,Y q),(Y q,Y r),(Y r,Y .s),(Y .s,Y p)]

theorem boundary4 (m : Surface G.edge Y fs) (x y : V) :
    flow ((cap Y fs).flatMap sides) x y = flow (rim4 Y) x y := by
  rw [cap,flow_head]
  unfold flow
  rw [side_sum m (unit_skew _ _)]
  have := unit_skew x y (Y p) (Y t)
  have := unit_skew x y (Y .s) (Y t)
  simp [sides,total,rim4,border]
  omega

theorem nodup4 (w : Fixed.Wheel G v Y) : (rim4 Y).Nodup ∧ oriented (rim4 Y) := by
  have h := w.rim.1
  constructor
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      rim4,Prod.mk.injEq] at *
    grind only
  intro a b m n
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,rim4,Prod.mk.injEq] at h m n
  grind only

theorem rim4_live (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs)
    (e : (x,y) ∈ rim4 Y) : touches (cap Y fs) x y := by
  have r := nodup_positive (nodup4 w).1 (nodup4 w).2 e
  exact nonzero_uses (by rw [boundary4 m,r]; omega)

theorem rim_live (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs)
    (e : (x,y) ∈ border Y) : touches fs x y := by
  apply nonzero_uses
  unfold flow
  rw [side_sum m (unit_skew x y)]
  exact (show flow (border Y) x y ≠ 0 by rw [rim_once w e]; omega)

theorem see_seat (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs) (i : Seat) :
    Seen fs (Y i) :=
  touched_seen (x := Y i) (y := Y (Shadow.next i))
    (rim_live w m (by cases i <;> simp [border,Shadow.next]))
end Xinghan.Joint.Support
