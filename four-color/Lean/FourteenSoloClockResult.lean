import FourteenSoloClockCircle

/-! 单点负闭路和十五节点负闭路都与严格交替等价。若无此交替，则每条负闭路都实际经过不同原顶点。 -/

namespace Xinghan.Joint.SoloClock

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

open EventBudget (flux crossing stays)
variable {i₄ : Time}

open Xinghan.Ten (dial dial_one)
open PulseLoop (windingCycle)

theorem build (a : table G Y N A) (r : alternating A N x) :
    ∃ u es, EqualEvents.cycle G A N u es ∧ stays x es ∧ es.length = 15 := by
  rcases r 0 with ⟨_,t⟩|⟨t,_⟩ <;>
    exact ⟨_,_,realize a r t,onePoint _ _,size _ _⟩

theorem iff_alternating (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ) (x : V) :
    (∃ u es k, windingCycle (cut G v) l Y Z ρ u es k ∧ stays x es) ↔
      alternating (grid (cut G v) l Y Z ρ) (mass (cut G v) l Y Z ρ) x := by
  have b := TenSlices.assemble n w d a m
  constructor
  · rintro ⟨u,es,k,h,r⟩
    exact (solo b h r).2.2
  intro f
  obtain ⟨u,es,h,r,_⟩ := build b f
  obtain ⟨k,g⟩ := PulseLoop.wind n w d a m h
  exact ⟨u,es,k,g,r⟩

theorem shortest (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ) :
    (∃ u es k, windingCycle (cut G v) l Y Z ρ u es k ∧ es.length = 15) ↔
    (∃ x, alternating (grid (cut G v) l Y Z ρ) (mass (cut G v) l Y Z ρ) x) := by
  have b := TenSlices.assemble n w d a m
  constructor
  · rintro ⟨u,es,k,h,r⟩
    have z := (EventBudget.sharp h.circuit.1 h.total h.nonzero r).1
    exact ⟨_,(solo b h z).2.2⟩
  rintro ⟨x,f⟩
  obtain ⟨u,es,h,_,r⟩ := build b f
  obtain ⟨k,g⟩ := PulseLoop.wind n w d a m h
  exact ⟨u,es,k,g,r⟩

end Xinghan.Joint.SoloClock
