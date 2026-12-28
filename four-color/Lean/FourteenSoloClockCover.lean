import FourteenSoloClockParity

/-! 每个相邻时刻对至少有一个 B 对半，每个三时刻窗口至多两个。十个窗口相加后，负闭路的奇性迫使全程严格交替。 -/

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

theorem bit (A : Time → V → Color → Int) (N : Int) (x : V) (i : Time) :
    gate A N x i = 0 ∨ gate A N x i = 1 := by
  unfold gate mark
  split <;> simp

theorem binary (A : Time → V → Color → Int) (N : Int) (x : V) (i : Time) :
    gate A N x i = 1 ↔ 2 * A i x cB = N := by
  unfold gate mark
  split <;> simp_all

theorem single (a : table G Y N A) (s : tie A N u₁) (i : u₁.day = i₀+1)
    (k : u₁.tone = cB ∨ u₁.tone = cC) (t : u₁.point = x) :
    1 ≤ gate A N x i₀ + gate A N x (i₀+1) := by
  have f := bit A N x i₀
  have g := bit A N x (i₀+1)
  unfold tie at s
  rw [i,t] at s
  rcases k with b|b <;> rw [b] at s
  · rw [(binary _ _ _ _).mpr s]
    omega
  rw [← a.second] at s
  rw [(binary _ _ _ _).mpr s]
  omega

theorem cover (a : table G Y (mass G l Y Z ρ) (grid G l Y Z ρ))
    (h : windingCycle G l Y Z ρ u₁ es α) (k : stays x es) (i : Time) :
    1 ≤ gate (grid G l Y Z ρ) (mass G l Y Z ρ) x i +
      gate (grid G l Y Z ρ) (mass G l Y Z ρ) x (i+1) := by
  obtain ⟨e,m,b⟩ := PulseLoop.crosses h (i+1)
  have p := PulseLoop.all h.circuit.1 e m
  rcases PulseLoop.across p b with ⟨j,r⟩|⟨j,r⟩
  · exact single a p.1 j r (k e m).1
  exact single a p.2.1 j r (k e m).2

theorem cap (a : table G Y N A) (x : V) (i : Time) :
    gate A N x i + gate A N x (i+1) + gate A N x (i+1+1) ≤ 2 := by
  have f := bit A N x i
  have g := bit A N x (i+1)
  have h := bit A N x (i+1+1)
  by_cases j : gate A N x i = 1 ∧ gate A N x (i+1) = 1 ∧ gate A N x (i+1+1) = 1
  · simp only [binary] at j
    have u := a.start (i+1) x
    have z := a.second i x
    have w := a.sum (i+1) x
    have p := a.nn (i+1) x cA
    have n := a.pos
    omega
  omega

end Xinghan.Joint.SoloClock
