import FourteenRimSignalPattern

/-! 把边界上的局部次序放回五个物理位置。无需列举任何着色。 -/

namespace Xinghan.Joint.RimSignal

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

theorem at_merge (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (h : Proper (cut G v).edge g) (r : reads fs (observed g) σ)
    (e : g (Y o) = g (Y (next (next o)))) : ∃ k, wave (rim Y fs σ) (next o) k := by
  have f : ¬Colorable G.edge := fun u => bad ((double_iff m.wheel.rim rfl).mpr u)
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := four_positions f (m.wheel.view o).rim h e
  obtain ⟨k,i,t,u,b,d⟩ := reroute ab ac ad bc bd cd
  simp only [pos,atSeat] at t u b d
  refine ⟨k,i,(zero m h r _).mpr (by rw [back_next]; exact e),?_,?_,?_,?_⟩
  · rw [outside m r,back_next,← e]
    exact t
  · rw [outside m r,back_next,← e,dir_symm _ (g (Y o))]
    exact u
  · rw [outside m r,back_next,Shadow.cycle,dir_symm,
      dir_symm (g (Y (next (next (next (next o)))))) (g (Y o))]
    exact b
  rw [Shadow.cycle,outside m r]
  exact d

theorem single_zero (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (f : balanced Y fs σ) : narrow (rim Y fs σ) := by
  obtain ⟨g,h,r⟩ := to_color m f
  obtain ⟨o,t⟩ := Fixed.has_merge m.wheel h
  exact ⟨next o,at_merge m bad h r t⟩

end Xinghan.Joint.RimSignal
