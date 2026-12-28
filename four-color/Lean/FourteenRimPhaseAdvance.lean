import FourteenRimPhaseClock

/-! 总有一种可逆选法使五位都反向。其余同号分量可继续独立改变。 -/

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

theorem next_trace (a : state G (roll Y) q r) : trace Y r = beyond .t :=
  (LongChain.recover .r).mp a.right

theorem make (b : state G Y p q) (d : trace Y r = beyond .t) (e : compatible G q r) :
    state G (roll Y) q r :=
  ⟨(LongChain.recover .r).mpr b.right,(LongChain.recover .r).mpr d,e⟩

theorem can (w : Wheel G v Y) (d : ¬DoubleUse G v) (b : state (cut G v) Y p q) :
    ∃ r, state (cut G v) (roll Y) q r ∧ track p q r := by
  let Y' := pos Y .s
  have h : trace Y' q = beyond .t := (LongChain.recover .s).mpr b.right
  have e : trace Y' p = beyond .r := (LongChain.recover .s).mpr b.left
  have a := LongChain.forced (w.view .s) d (LongChain.reverse b.ok) h e
  let L := patch (cut G v) q false (Y' .t)
  let r := fun x => !AgreeSwitch.flipAt L p x
  refine ⟨r,make b ?_ (LongChain.invert (LongChain.change (LongChain.reverse b.ok) (Y' .t) false)),?_⟩
  · have g : trace Y' r = beyond .q := by
      have i := (TwinField.trace_flip a p).trans (congrArg (TwinField.turn .t) e)
      funext j
      change (!(trace Y' (AgreeSwitch.flipAt (patch (cut G v) q false (Y' .t)) p) j)) = _
      rw [i]
      cases j <;> simp [TwinField.turn,AgreeSwitch.flipAt,TwinNumbers.beyond,atSeat,next,SingleSeat.atOne]
    exact (LongChain.recover .s).mp g
  intro x i
  have m : ¬L x := fun x' => Bool.false_ne_true ((CrossBalance.apart x').symm.trans i)
  simp [r,AgreeSwitch.flipAt,m]

theorem actual (w : Wheel G v Y) (d : ¬DoubleUse G v) (b : state (cut G v) Y p q)
    (a : fringe (cut G v) Y Z) :
    ∃ r, state (cut G v) (roll Y) q r ∧ phase (roll Z) q r = tick (phase Z p q) := by
  obtain ⟨r,h,k⟩ := can w d b
  exact ⟨r,h,step a b k⟩

end Xinghan.Joint.RimPhase
