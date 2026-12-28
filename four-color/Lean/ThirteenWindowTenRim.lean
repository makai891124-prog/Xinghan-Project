import ThirteenWindowTenFlat

/-! 转动外圈的起读位置，整数 2 不变。 -/

namespace Xinghan.Joint.WindowTen

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate scene)
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.Shadow (Ink Seat Chart)
open Xinghan.Fixed (pos lanePin Good Wheel)
open Xinghan.BitFiber
open Xinghan.Flux (Surface)
variable {Y Z : Seat → V} {α β γ δ η θ ι : V → Color} {ts : List (Face V)} {o : Seat}
open Xinghan.Joint.Relay
open Xinghan.Joint.Completion (real_difference differ)
variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {bad : ¬DoubleUse G v}

open Xinghan.Joint.Views (copy_inside copy_keeps)
open Xinghan.Joint.Windows (film role stillD stillMask incompatible)
variable {n : Nat}

open Xinghan.Joint.Flights
open Xinghan.Joint.Fourteen (Signal Tail Line Read gap off weight)
variable {X : Nat → V → Color}

theorem run.at_rim (h : run G l Y X) (j : Seat) :
    Fourteen.read (bits X (Y j)) =
      Fourteen.read (Windows.prescribed (Shadow.atSeat .r j)) := by
  simp only [Fourteen.read,bits]
  rw [h.rim 0 (by omega),h.rim 1 (by omega),h.rim 2 (by omega),h.rim 3 (by omega),
    h.rim 4 (by omega),h.rim 5 (by omega),h.rim 6 (by omega)]
  cases j <;> simp [Windows.prescribed,role,Shadow.atSeat,Shadow.raw,Shadow.next,tones]

theorem run.outer (h : run G l Y X) : lineSum (flux X) (Ten.border Y) = 2 := by
  have m (i : Seat) : flux X (Y i) (Y (Shadow.next i)) =
      Windows.outerEdge (Shadow.atSeat .r i) := by
    rw [flux,h.at_rim,h.at_rim,← Shadow.next_at,Windows.boundary_value]
  have a := m .p
  have b := m .q
  have c := m .r
  have d := m .s
  have e := m .t
  simp [lineSum,Ten.border,Windows.outerEdge,Shadow.atSeat,Shadow.next] at *
  omega

theorem run.obstruction (h : run G l Y X) (r : RimLaw G.edge Y) (k : same X l 0 10)
    (one : ∀ i ∈ l, separate_site X i)
    (each : ∀ i j u, G.edge i j → G.edge j u → G.edge u i → meet_face X i j u) : False := by
  have a := h.outer
  have b := r (flux X) (fun _ _ => Fourteen.reverse_weight _ _)
    (fun i j u s t v => h.flat k s t v (one i (h.table.2 _ _ s).1) (one j (h.table.2 _ _ t).1)
      (one u (h.table.2 _ _ v).1) (each i j u s t v))
  omega

end Xinghan.Joint.WindowTen
