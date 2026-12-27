import ThirteenCompletionReads

/-! 把五个起点的读数放回同一张面表。不把不可着色或无双重复用写进结构的定义。 -/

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

open Xinghan.Fixed (pos lanePin)
open Xinghan.BitFiber (mask Same)
variable {Y : Seat → V} {α β γ : V → Color} {ts : List (Face V)}

structure scene (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
    (ts : List (Face V)) : Prop where
  supp : Supports G s
  robust : resilient G s
  large : broad G s
  faces : triangular G s
  wheel : Fixed.Wheel G v Y
  shortest : Surgery.minimum (cut G v) Y ts
  span : TriangleSpan (cut G v).edge
  links : ConnectedLinks (cut G v).edge ts
  edges : ∀ a b, Support.touches ts a b ↔ (cut G v).edge a b
  sites : TableCore.roster ts (s.erase v)
  size : ts.length + 7 = 2 * (s.erase v).length
  views : ∀ o, reading G v (pos Y o) (s.erase v) ts

theorem build (h : Critical G s) (t : triangular G s) (w : Fixed.Wheel G v Y)
    (q : Surgery.minimum (cut G v) Y ts) (p : TriangleSpan (cut G v).edge)
    (k : ConnectedLinks (cut G v).edge ts)
    (e : ∀ a b, Support.touches ts a b ↔ (cut G v).edge a b) :
    scene G s v Y ts := by
  have g := enough h w.planar
  have r := real_list h.supp g e
  exact ⟨h.supp,critical_resilient h,g,t,w,q,p,k,e,r,(Disc.disc_integral w q r).2.2,
    all_starts h w r q⟩

theorem every_hub (h : Critical G s) (pl : Planar G) (t : triangular G s)
    (m : Rim G v l) (n : l.length = 5) : ∃ Y ts, scene G s v Y ts := by
  obtain ⟨Y,fs,w,a⟩ := FillRim.wheel_table h pl t m n
  obtain ⟨g,ts,q,k,e⟩ := Disc.critical_geometry w a h
  exact ⟨Y,ts,build h t w q g k e⟩

end Xinghan.Joint.Completion
