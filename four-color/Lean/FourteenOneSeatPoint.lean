import FourteenClusterParityResult

/-! 一份完整着色在五个邻点中恰有一种颜色出现一次。把它与中心色编在同一边。 -/

namespace Xinghan.Joint.OneSeat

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
open Xinghan.Joint.StripFlow (sheet)
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}
open Xinghan.Joint.BinaryRows
open Xinghan.Joint.Relative (one realizes localRule)
open Xinghan.Joint.Repaint (first second)
variable {g : V → Color}
open Xinghan.Joint.FaceParity
open Xinghan.Joint.Relative (zone shared)
open Xinghan.Euler (neighbors mem_neighbors neighbors_nodup)
open Xinghan.Joint.ClusterParity
open Xinghan.Shadow (atSeat)
open Xinghan.Boundary (exchange exchange_twice)

def single (Y : Seat → V) (μ : V → Bool) :=
  ∃ i, ∀ j, μ (Y j) = true ↔ j = i

theorem seat_of (w : Fixed.Wheel G v Y) (e : G.edge v x) : ∃ i, Y i = x := by
  have p := (w.rim.2 _).mpr e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with a|a|a|a|a
  · exact ⟨.p,a.symm⟩
  · exact ⟨.q,a.symm⟩
  · exact ⟨.r,a.symm⟩
  · exact ⟨.s,a.symm⟩
  exact ⟨.t,a.symm⟩

theorem lonely (w : Fixed.Wheel G v Y) (a : Proper G.edge g)
    (p : g (Y .p) = g (Y .r)) :
    ∃ x, G.edge v x ∧ ∀ y, G.edge v y → g y = g x → y = x := by
  have q := a _ _ (w.ring .q)
  have r := a _ _ (w.ring .r)
  have s := a _ _ (w.ring .s)
  have t := a _ _ (w.ring .t)
  simp only [Shadow.next] at q r s t
  rcases SignField.extra_repeat w a p with e|e
  · refine ⟨Y .s,w.spoke .s,?_⟩
    intro y h n
    have k := (w.rim.2 _).mpr h
    simp only [List.mem_cons,List.not_mem_nil] at k
    grind only
  refine ⟨Y .t,w.spoke .t,?_⟩
  intro y h n
  have k := (w.rim.2 _).mpr h
  simp only [List.mem_cons,List.not_mem_nil] at k
  grind only

theorem unique (w : Fixed.Wheel G v Y) (a : Proper G.edge g) :
    ∃ x, G.edge v x ∧ ∀ y, G.edge v y → g y = g x → y = x := by
  obtain ⟨i,h⟩ := Fixed.has_merge w (c := g) (fun _ _ e => a _ _ e.1)
  exact lonely (w.view i) a h

end Xinghan.Joint.OneSeat
