import FourteenRimPhaseState

/-! 固定物理位置。下一份报告所给的五位读数之中，四位必然反向，剩下一位的自由度恰好等价于一个分量是否保向。 -/

namespace Xinghan.Joint.RimPhase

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

open Relative (one)
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
variable {Z U : Seat → V} {ρ τ : Seat → Bool} {i₁ i₂ : Seat}

def roll (Z : Seat → V) := pos Z .r

def track (p q r : V → Bool) := ∀ x, q x = true → r x = (!p x)

def tick (ρ : Seat → Bool) (i : Seat) := !(ρ (atSeat .r i))

theorem fringe_roll (a : fringe G Y Z) : fringe G (roll Y) (roll Z) := by
  intro i
  have h := a (atSeat .r i)
  rw [show next (atSeat .r i) = atSeat .r (next i) from Xinghan.Shadow.reindex _ _ .q] at h
  exact h

theorem four (a : fringe G Y Z) (b : state G Y p q) (r : V → Bool)
    (i : Seat) (d : i ≠ .r) :
    phase (roll Z) q r i = tick (phase Z p q) i := by
  obtain ⟨e,f,_,g,_⟩ := boundary a b
  cases i <;> simp_all [phase,tick,roll,pos,atSeat,next]

theorem fifth (Z : Seat → V) (p q r : V → Bool) :
    phase (roll Z) q r .r = tick (phase Z p q) .r ↔ r (Z .t) = (!p (Z .t)) := by
  simp [phase,tick,roll,pos,atSeat,next]

theorem precise (a : fringe G Y Z) (b : state G Y p q) :
    phase (roll Z) q r = tick (phase Z p q) ↔ r (Z .t) = (!p (Z .t)) := by
  refine ⟨fun h => (fifth _ _ _ _).mp (congrFun h .r),fun e => ?_⟩
  funext i
  by_cases h : i = .r
  · subst i
    exact (fifth _ _ _ _).mpr e
  exact four a b r i h

theorem step (a : fringe G Y Z) (b : state G Y p q) (k : track p q r) :
    phase (roll Z) q r = tick (phase Z p q) :=
  (precise a b).mpr (k _ (boundary a b).2.2.2.2)

end Xinghan.Joint.RimPhase
