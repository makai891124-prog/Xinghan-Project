import FourteenWindingParity

/-! 把一般出口等价改写成一个标量非零。它是一份静态实现的三方向绕数。 -/

namespace Xinghan.Joint.Winding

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

theorem value (m : Completion.scene G s v Y fs) (f : balanced Y fs σ) :
    gates (rim Y fs σ) ↔ winding (rim Y fs σ) ≠ 0 := by
  have z := run m f
  constructor
  · intro t
    have := z.odd t
    unfold signed at this
    omega
  exact fun n => Classical.byContradiction fun t => n (z.even t)

def nonvanishing (Y : Seat → V) (fs : List (Face V)) :=
  ∃ σ, balanced Y fs σ ∧ winding (rim Y fs σ) ≠ 0

theorem witness (m : Completion.scene G s v Y fs) : nonvanishing Y fs ↔ DoubleUse G v := by
  rw [← exit_iff m]
  exact ⟨fun ⟨_,f,h⟩ => ⟨_,f,(value m f).mpr h⟩,fun ⟨_,f,h⟩ => ⟨_,f,(value m f).mp h⟩⟩

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs → nonvanishing Y fs

theorem four_iff_winding : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  exact ⟨fun h V G s v Y fs m => (witness m).mpr (h V G s v Y fs m),
         fun h V G s v Y fs m => (witness m).mp (h V G s v Y fs m)⟩

end Xinghan.Joint.Winding
