import FourteenRimShellToggle

/-! 在固定第二份报告的纤维中，能否只翻第五位，与该点是否有同号路抵达外圈恰好等价。 -/

namespace Xinghan.Joint.RimShell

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

open SignedSum (change marked nn factor exchange)
open PhaseMass (mass)
variable {F : (Seat → Bool) → Int} {P₄ : (Seat → Bool) → Prop} {is : List Seat}


open PhaseSteps (code wheel onward reverse five_roll five_tick)
variable {I : Type} {i₃ : Seat} {τ' : Seat → Bool}

theorem fixed (b : state G Y p q) (c : state G Y r q) (e : rooted G Y q x) :
    p x = r x := by
  obtain ⟨i,h⟩ := e
  have t {x y} (k : patch G q true x y) : p x = r x ↔ p y = r y := by
    induction k with
    | start => rfl
    | @step y z t e a ih =>
      have k : G.edge y z := e.elim id (fun h => G.symm h)
      have u : q y = q z := (CrossBalance.apart t).trans (Eq.symm a)
      have m := SquareTurn.off ((b.ok _ _ k).resolve_right (not_not.mpr u))
      have n := SquareTurn.off ((c.ok _ _ k).resolve_right (not_not.mpr u))
      rw [ih,m,n]
      simp
  exact (t h).mpr (congrFun (b.left.trans c.left.symm) i)

theorem exact_toggle (a : fringe G Y Z) (b : state G Y p q) :
    (∃ r, state G Y r q ∧ phase Z r q = toggle (phase Z p q) .t) ↔
      ¬rooted G Y q (Z .t) := by
  refine ⟨?_, free a b⟩
  rintro ⟨r,c,e⟩ k
  have t := congrFun e .t
  simp [phase,toggle,fixed c b k] at t

theorem endpoint (b : state G Y p q) :
    rooted G Y q x ↔ patch G q true x (Y .q) ∨ patch G q true x (Y .s) := by
  refine ⟨?_,fun e => e.elim (fun n => ⟨.q,n⟩) (fun n => ⟨.s,n⟩)⟩
  rintro ⟨i,e⟩
  have h : beyond .r i = true := (congrFun b.right i).symm.trans (show q (Y i) = true from CrossBalance.apart e)
  cases i <;> simp [TwinNumbers.beyond,SingleSeat.atOne,atSeat,next] at h <;> first | exact Or.inl e | exact Or.inr e

end Xinghan.Joint.RimShell
