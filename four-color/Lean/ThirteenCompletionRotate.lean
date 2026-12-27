import ThirteenCompletionColor

/-! 改变五圈起读点只把边界表循环移位。同一张最短面表对五个位置同时有效。 -/

namespace Xinghan.Joint.Completion

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}
open Xinghan.Joint.Insert
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum neighbors mem_neighbors)
open Xinghan.Joint.Omit
variable {π : V → V}
open Xinghan.Joint.Transfer
open Xinghan.Joint.Rank (triangle_free edge_bounds)
open Xinghan.Joint.Obstruction
open Xinghan.Joint.FillRim (critical_resilient automatic_geometry)
open Xinghan.Boundary (Colorable Proper Color)
open Xinghan.Shadow (Ink Seat)
open Xinghan.Flux (Surface)

open Xinghan.Ten (border)
open Xinghan.Fixed (pos)

variable {Y Z : Seat → V} {ts : List (Face V)}

theorem advance (Y : Seat → V) (o : Seat) :
    (border (pos Y o)).Perm (border (pos Y (Shadow.next o))) := by
  have p := (List.perm_append_singleton (pos Y o .p,pos Y o .q)
    [(pos Y o .q,pos Y o .r),(pos Y o .r,pos Y o .s),
      (pos Y o .s,pos Y o .t),(pos Y o .t,pos Y o .p)]).symm
  cases o <;> exact p

theorem rotated (Y : Seat → V) (o : Seat) : (border Y).Perm (border (pos Y o)) := by
  have k : (border Y).Perm (border (pos Y .p)) := .refl _
  have q := k.trans (advance Y .p)
  have r := q.trans (advance Y .q)
  have s := r.trans (advance Y .r)
  have t := s.trans (advance Y .s)
  cases o
  · exact k
  · exact q
  · exact r
  · exact s
  exact t

theorem same_surface (m : (border Y).Perm (border Z))
    (k : Surface G.edge Y ts) : Surface G.edge Z ts := by
  obtain ⟨a,b,c⟩ := k
  exact ⟨a,b,c.trans ((m.append_right _).append_right _)⟩

theorem same_min (p : Surgery.minimum G Y ts) (o : Seat) :
    Surgery.minimum G (pos Y o) ts :=
  ⟨same_surface (rotated Y o) p.1,fun _ n =>
    p.2 _ (same_surface (rotated Y o).symm n)⟩

end Xinghan.Joint.Completion
