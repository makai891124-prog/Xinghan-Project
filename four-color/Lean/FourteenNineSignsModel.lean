import FourteenFrozenRoutesResult

/-! 同一九点图的十一张有向三角面。甲与乙的面和只在共边的两张面上相反。 -/

namespace Xinghan.Joint.NineSigns

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream


open Xinghan.Joint.ExchangeDisk
open Xinghan.Joint.ExchangeDisk.Point
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.CommonEdge (fromPanel)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.SquareStep (feeds narrow label small centered)
open Xinghan.Joint.FrozenRoutes (code)
variable {g : Point → Color} {F : Point → Point → Int}

def cells : List (Face Point) :=
  [(P,Q,U),(Q,R,S),(Q,S,U),(U,S,I),(I,S,T),(P,U,V),
    (U,W,V),(U,I,W),(I,T,W),(T,V,W),(T,P,V)]

def same (g g' : Point → Color) :=
  ∀ f ∈ cells, row (fromPanel g) f = row (fromPanel g') f

theorem changed :
    ∀ f ∈ cells, row (fromPanel (initial false)) f ≠ row (fromPanel (initial true)) f ↔
      f = (U,W,V) ∨ f = (T,V,W) := by
  intro f h
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [row_at,fromPanel,centered,label,Relative.one,initial,ca,cb,cc,cd,tones]

def answer : Point → Color
  | P | S | W => ca
  | Q | V => cc
  | R | T | U => cb
  | I | O => cd

theorem finished : Proper graph.edge answer := by
  intro x y h
  rcases h with t|t <;> cases t <;> simp [answer,ca,cb,cc,cd,tones]

theorem preserves : same (initial false) answer := by
  intro f h
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem adjacent : feeds rim .q (fromPanel answer) := by
  intro i
  cases i <;> rfl

end Xinghan.Joint.NineSigns
