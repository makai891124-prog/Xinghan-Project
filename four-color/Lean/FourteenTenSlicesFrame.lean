import FourteenPulseMassResult

/-! 沿旧十时刻记号的方向编号。上一个时刻的表由下一时刻转两席得到，同时反转第三点各方向。此处只移动读数坐标。 -/

namespace Xinghan.Joint.TenSlices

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

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

def index (i : Time) := turn (i.val % 5)

def frame (Y : Seat → V) (i : Time) := pos Y (index i)

def signs (ρ : Seat → Bool) (i : Time) (j : Seat) :=
  if i.val % 2 = 0 then ρ (atSeat (index i) j) else !(ρ (atSeat (index i) j))

theorem start (Y : Seat → V) : frame Y 0 = Y := by
  funext i
  cases i <;> rfl

theorem init (ρ : Seat → Bool) : signs ρ 0 = ρ := by
  funext i
  cases i <;> rfl

theorem advance (i : Time) : atSeat (index (i+1)) .r = index i := by
  have h (j) : Ten.number (atSeat j .r) = (Ten.number j + 2) % 5 := by cases j <;> rfl
  apply Ten.number_inj
  rw [h,index,index,Ten.number_turn,Ten.number_turn,Fin.val_add]
  change (3 * (((i.val+1)%10)%5) % 5 + 2) % 5 = _
  omega

theorem step (Y : Seat → V) (i : Time) : roll (frame Y (i+1)) = frame Y i := by
  funext j
  simp only [roll,frame,pos,← Shadow.reindex,advance]

theorem signStep (ρ : Seat → Bool) (i : Time) : tick (signs ρ (i+1)) = signs ρ i := by
  funext j
  simp only [tick,signs,← Shadow.reindex,advance]
  have h : (i+1).val = (i.val+1)%10 := Fin.val_add i 1
  rw [h]
  split <;> split <;> first | omega | simp

theorem view (w : Wheel G v Y) (i : Time) : Wheel G v (frame Y i) := w.view (index i)

theorem fringeAt (a : fringe G Y Z) (i : Time) : fringe G (frame Y i) (frame Z i) := by
  intro j
  have h := a (atSeat (index i) j)
  rw [show next (atSeat (index i) j) = atSeat (index i) (next j)
      from Shadow.reindex _ _ .q] at h
  exact h

end Xinghan.Joint.TenSlices
