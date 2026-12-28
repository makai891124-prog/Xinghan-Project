import FourteenPiecesCut

/-! 用同一个色名约定取出五份定向记录。取值只用五圈上的 A B A C D。 -/

namespace Xinghan.Joint.Pieces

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
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}

theorem tone (m : Completion.scene G s v Y fs)
    (p : Panel G v (pos Y o) l Completion.tones g) :
    wave (rim Y fs (report (observed g))) (next o) (-1) := by
  have v := p.chart
  have r := read_report (colors_local m.shortest.1.1 p.proper)
  have a : g (Y o) = (false,false) := v.read .p
  have b : g (Y (next o)) = (true,false) := v.read .q
  have c : g (Y (next (next o))) = (false,false) := v.read .r
  have d : g (Y (next (next (next o)))) = (true,true) := v.read .s
  have e : g (Y (next (next (next (next o))))) = (false,true) := v.read .t
  refine ⟨.inr rfl,?_,?_,?_,?_,?_⟩
  · rw [outside m r,back_next,a,b,c]; rfl
  · rw [outside m r,back_next,b,c,d]; rfl
  · rw [outside m r,back_next,c,d,e]; rfl
  · rw [outside m r,back_next,Shadow.cycle,d,e,a]; rfl
  rw [Shadow.cycle,outside m r,a,b,show back o = next (next (next (next o))) from rfl,e]
  rfl

theorem get_wave (m : Completion.scene G s v Y fs) (i : Seat) :
    ∃ σ, balanced Y fs σ ∧ wave (rim Y fs σ) i (-1) := by
  obtain ⟨g,h⟩ := (m.views (back i)).first
  have t := tone m h
  rw [next_back] at t
  exact ⟨_,from_color m h.proper,t⟩

end Xinghan.Joint.Pieces
