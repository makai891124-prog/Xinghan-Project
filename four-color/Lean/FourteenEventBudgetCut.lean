import FourteenEventBudgetBound

/-! 把十层圆筒从任意两层之间剪开。每条闭路穿过每一道切口的有向净次数，都等于总时差除以十。 -/

namespace Xinghan.Joint.EventBudget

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

open TenSlices (frame signs grid interior)
open IndependentFields (member)
open PulseField (peaks)

variable {R₀ : X → X → Prop} {W₀ : X → X → Int}
  {H₁ : Time → V → Color → Prop} {g : Time → V → Color}
  {i₃ : Time}

open EqualEvents (Event spot tie link clash carry changeBit forked)
variable {u₁ w₁ z₁ : Event V} {ψ : Event V → Int} {es : List (Edge (Event V))}

variable {K : (V → Bool) → (V → Bool) → Prop} {η : Seat → Bool}

open SharedTruth (date happens sample spread Chain nextDay)
variable {T : Chain V} {n₀ m₀ : Nat}

open TimeTrace (lag)
variable {s₁ : List (Edge (Event V))} {α : Int}

def phaseAt (i j : Time) : Int := ((i.val : Int) - j.val) % 10

def flux (j : Time) (u w : Event V) : Int :=
  if u.day = w.day then 0 else if w.day = u.day + 1 then
    (if w.day = j then -1 else 0) else (if u.day = j then 1 else 0)

theorem jump (i j : Time) :
    phaseAt (i+1) j - phaseAt i j = if i+1 = j then -9 else 1 := by
  simp only [phaseAt,Fin.val_add,Fin.ext_iff]
  change (((((i.val+1)%10 : Nat) : Int) - j.val) % 10) - _ =
    if (i.val+1)%10 = j.val then -9 else 1
  split <;> omega

theorem jumpEdge (e : link G A N u₁ w₁) (j : Time) :
    lag u₁ w₁ + phaseAt w₁.day j - phaseAt u₁.day j = 10 * flux j u₁ w₁ := by
  rcases e.2.2 with h|h|h
  · simp [flux,lag,h.1]
  · have a := (TimeTrace.minus h).1
    have k : u₁.day ≠ w₁.day := by rw [h.1]; exact EqualEvents.diff _
    rw [a,flux,ite_eq_right k,ite_eq_left h.1,h.1]
    have t := jump u₁.day j
    split at t <;> split <;> first | contradiction | omega
  have a := (TimeTrace.plus h).1
  have k : u₁.day ≠ w₁.day := by rw [h.1]; exact Ne.symm (EqualEvents.diff _)
  have b : w₁.day ≠ u₁.day + 1 := by
    intro r
    rw [lag,ite_eq_right k,ite_eq_left r] at a
    omega
  rw [a,flux,ite_eq_right k,ite_eq_right b,h.1]
  have t := jump w₁.day j
  split at t <;> split <;> first | contradiction | omega

theorem net (k : Travel (link G A N) u₁ w₁ es) (j : Time) :
    lineSum lag es + phaseAt w₁.day j - phaseAt u₁.day j = 10 * lineSum (flux j) es := by
  induction k with
  | here => simp [lineSum]
  | next e _ ih =>
    rw [line_cons,line_cons]
    have a := jumpEdge e j
    omega

theorem allCuts (k : Travel (link G A N) u₁ u₁ es)
    (h : lineSum lag es = 10 * α) (j : Time) : lineSum (flux j) es = α := by
  have a := net k j
  omega

end Xinghan.Joint.EventBudget
