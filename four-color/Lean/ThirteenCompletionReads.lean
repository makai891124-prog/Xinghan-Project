import ThirteenCompletionReal

/-! 固定任一种起读位置后，从任意合法的配色出发，可取另外两份在真实内点处两两有别的分组。 -/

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

structure triple (G : Graph V) (v : V) (Y : Seat → V) (l : List V)
    (ts : List (Face V)) (α β γ : V → Color) : Prop where
  base : Panel G v Y l tones α
  second : Panel G v Y l tones β
  third : Panel G v Y l tones γ
  ab : Same (lanePin Y l) α β
  ac : Same (lanePin Y l) α γ
  left : differ ts Y α β
  right : differ ts Y α γ
  apart : differ ts Y β γ

theorem other_panel (p : Panel G v Y l tones α) (q : p.legal β) :
    Panel G v Y l tones β :=
  ⟨p.wheel,p.finite,q.1,Twin.chart_of_same p.chart q.2,p.pair⟩

theorem two_more (p : Panel G v Y l tones α)
    (r : TableCore.roster ts l) (m : Surface (cut G v).edge Y ts)
    (bad : ¬DoubleUse G v) : ∃ β γ, triple G v Y l ts α β γ := by
  obtain ⟨β,γ,k,h,a,b,d,e,f⟩ :=
    three_masks p.wheel p.finite p.proper p.chart p.pair m bad
  have c : Same (lanePin Y l) β γ :=
    fun _ t => (b _ t).trans (a _ t).symm
  exact ⟨β,γ,p,other_panel p ⟨k,a⟩,other_panel p ⟨h,b⟩,a,b,
    real_difference r a d.symm,real_difference r b e.symm,real_difference r c f.symm⟩

structure reading (G : Graph V) (v : V) (Y : Seat → V) (l : List V)
    (ts : List (Face V)) : Prop where
  table : Surgery.minimum (cut G v) Y ts
  first : ∃ α, Panel G v Y l tones α
  extend : ∀ α, Panel G v Y l tones α → ∃ β γ, triple G v Y l ts α β γ

theorem all_starts (h : Critical G s) (w : Fixed.Wheel G v Y)
    (r : TableCore.roster ts (s.erase v)) (m : Surgery.minimum (cut G v) Y ts)
    (o : Seat) : reading G v (pos Y o) (s.erase v) ts :=
  ⟨same_min m o,initial h (w.view o),fun _ p =>
    two_more p r (same_min m o).1 (h.no_double w.rim (by simp))⟩

end Xinghan.Joint.Completion
