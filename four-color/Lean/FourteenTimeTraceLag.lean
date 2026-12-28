import FourteenSharedTruthTrail

/-! 事件边的时间增量取沿真实轨道的方向。同层记零，跨层根据方向记正负一。经过每条边后，横坐标仍匹配事件的层号。 -/

namespace Xinghan.Joint.TimeTrace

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

def lag (u w : Event V) : Int :=
  if u.day = w.day then 0 else if w.day = u.day + 1 then -1 else 1

theorem oneStep (u w : Event V) : -1 ≤ lag u w ∧ lag u w ≤ 1 := by
  unfold lag
  split
  · decide
  split <;> decide

theorem same (e : clash G u₁ w₁) : lag u₁ w₁ = 0 ∧ changeBit u₁ w₁ = 1 := by
  simp [lag,changeBit,e.1]

theorem minus (e : carry u₁ w₁) :
    lag u₁ w₁ = -1 ∧ changeBit u₁ w₁ = 0 := by
  simp [lag,changeBit,e.1,EqualEvents.diff]

theorem plus (e : carry w₁ u₁) :
    lag u₁ w₁ = 1 ∧ changeBit u₁ w₁ = 0 := by
  have f : u₁.day ≠ w₁.day := Ne.symm (by rw [e.1]; exact EqualEvents.diff _)
  have d : w₁.day ≠ u₁.day + 1 := by
    rw [e.1,Ten.two_ticks]
    intro t
    have k := congrArg Fin.val t
    rw [Fin.val_add] at k
    change w₁.day.val = (w₁.day.val+2)%10 at k
    omega
  simp only [lag,changeBit,ite_eq_right f,ite_eq_right d,and_self]

theorem atEnd (e : link G A N u₁ w₁) (i : u₁.day = date n₀)
    (d : (m₀ : Int) = n₀ + lag u₁ w₁) : w₁.day = date m₀ := by
  rcases e.2.2 with h|h|h
  · rw [(same h).1] at d
    rw [show m₀ = n₀ from by omega,← i,h.1]
  · rw [(minus h).1] at d
    rw [h.1,i,show n₀ = m₀ + 1 from by omega,← nextDay]
  rw [(plus h).1] at d
  have k : w₁.day + 1 = date m₀ + 1 := by
    rw [← h.1,i,show m₀ = n₀ + 1 from by omega,← nextDay]
  apply Fin.ext
  have a := congrArg Fin.val k
  simp only [Fin.val_add] at a
  omega

end Xinghan.Joint.TimeTrace
