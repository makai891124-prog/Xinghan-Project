import FourteenPhaseStepsResult

/-! 固定中间报告，翻转起点分量之外的所有图内顶点。这个变换是有限支撑上一个对合。 -/

namespace Xinghan.Joint.PhaseMass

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

open RimPhase (state fringe phase roll tick track rooted)
open IndependentFields (shift translate member)
open SignedSum (acc mark)
variable {k₀ : Nat} {P : V → Prop} {X : Type}

open PhaseSteps (opposite feasible)
open Xinghan.Fixed (switchCube cube_nodup)
open AgreeSwitch (flipAt)
variable {P₃ : List X} {F' H' : X → Int}

noncomputable def move (G : Graph V) (l : List V) (Y : Seat → V) (q : V → Bool) :=
  flipAt (fun x => x ∈ l ∧ ¬patch G q false (Y .r) x)

theorem twice (G : Graph V) (l : List V) (Y : Seat → V) (q p : V → Bool) :
    move G l Y q (move G l Y q p) = p := AgreeSwitch.twice _ _

theorem inside (G : Graph V) (Y : Seat → V) (q : V → Bool) (k : p ∈ switchCube l) :
    move G l Y q p ∈ switchCube l := by
  refine member.mpr fun x d => ?_
  simp [move,flipAt,d,member.mp k x d]

theorem value (G : Graph V) (Y : Seat → V) (p q : V → Bool) (k : x ∈ l) :
    move G l Y q p x = (!flipAt (patch G q false (Y .r)) p x) := by
  by_cases e : patch G q false (Y .r) x <;> simp [move,flipAt,e,k]

theorem same (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (b : state (cut G v) Y p q) (j₀ : q ∈ switchCube l) :
    state (cut G v) (roll Y) q (move (cut G v) l Y q p) ∧
    track p q (move (cut G v) l Y q p) := by
  have h : trace (pos Y .s) q = beyond .t := (LongChain.recover .s).mpr b.right
  have e : trace (pos Y .s) p = beyond .r := (LongChain.recover .s).mpr b.left
  have a := LongChain.forced (w.view .s) d (LongChain.reverse b.ok) h e
  let L := patch (cut G v) q false (Y .r)
  have m (x) (i : x ∈ l) := value (cut G v) Y p q i
  refine ⟨RimPhase.make b ?_ ?_,?_⟩
  · have t : trace (pos Y .s) (move (cut G v) l Y q p) = beyond .q := by
      have i : trace (pos Y .s) (flipAt L p) = TwinField.turn .t (beyond .r) :=
        (TwinField.trace_flip a p).trans (congrArg (TwinField.turn .t) e)
      funext j
      rw [show trace (pos Y .s) (move (cut G v) l Y q p) j = _ from m (pos Y .s j) (TwinNumbers.inside n (w.view .s) j)]
      change (!(trace (pos Y .s) (flipAt L p) j)) = _
      rw [i]
      cases j <;> simp [TwinField.turn,flipAt,TwinNumbers.beyond,atSeat,next,SingleSeat.atOne]
    exact (LongChain.recover .s).mp t
  · intro x y i
    unfold SquareTurn.apart
    rw [m _ (n.2 x y i).1,m _ (n.2 x y i).2]
    exact LongChain.invert (LongChain.change (LongChain.reverse b.ok) (Y .r) false) _ _ i
  intro x i
  have u : x ∈ l := Classical.byContradiction fun j => Bool.false_ne_true ((member.mp j₀ x j).symm.trans i)
  have k : ¬ L x := fun y => Bool.false_ne_true ((CrossBalance.apart y).symm.trans i)
  rw [m x u]
  change (!flipAt L p x) = _
  simp [flipAt,k]

end Xinghan.Joint.PhaseMass
