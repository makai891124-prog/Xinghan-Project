import FourteenDirectedResult

/-! 本段只需平面五轮、一张最短定向面表与实际边的覆盖。无须预设五种读数或三份实现。 -/

namespace Xinghan.Joint.StripFlow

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
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}

structure sheet (G : Graph V) (v : V) (Y : Seat → V) (fs : List (Face V)) : Prop where
  wheel : Fixed.Wheel G v Y
  shortest : Surgery.minimum (cut G v) Y fs
  edges : ∀ i j, Support.touches fs i j ↔ (cut G v).edge i j

theorem underlying (m : Completion.scene G s v Y fs) : sheet G v Y fs :=
  ⟨m.wheel,m.shortest,m.edges⟩

theorem integral (p : sheet G v Y fs) : exact_table (cut G v) fs := by
  have eq : cut G v = cut (TableCore.reduced G v fs) v := by
    apply graph_eq
    funext x y
    exact propext ((p.edges x y).symm.trans ((LiftWalk.all_edges p.wheel p.shortest).trans
      TableCore.reduced_edge.symm))
  rw [eq]
  obtain ⟨s,r⟩ := TableCore.roster_exists fs
  have u := Disc.prepared p.wheel p.shortest r
  obtain ⟨_,a,b⟩ := Disc.disc_integral p.wheel p.shortest r
  exact fun _ _ t f => peel u (by omega) t f

end Xinghan.Joint.StripFlow
