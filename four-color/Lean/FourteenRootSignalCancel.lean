import FourteenRimShellFixed

/-! 不接边界的所有实现，按保持第二份报告的对合配对。只要单翻第五位反号，此处的带符号总数就消失。 -/

namespace Xinghan.Joint.RootSignal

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

open RimShell (toggle)
open JointSign (value product)

noncomputable def row (G : Graph V) (l : List V) (Y Z : Seat → V) (q : V → Bool)
    (F : (Seat → Bool) → Int) :=
  acc (switchCube l) fun p => mark (state G Y p q) * F (phase Z p q)

theorem inside (G : Graph V) (x : V) (a : q ∈ switchCube l) (b : p ∈ switchCube l) :
    flipAt (patch G q true x) p ∈ switchCube l := by
  refine member.mpr fun y e => ?_
  have k : ¬patch G q true x y := fun h =>
    Bool.false_ne_true ((member.mp a y e).symm.trans (CrossBalance.apart h))
  simp [flipAt,k,member.mp b y e]

theorem cancel (n : l.Nodup) (a : fringe G Y Z) (b : q ∈ switchCube l)
    (e : ¬rooted G Y q (Z .t)) (h : ∀ ρ, F (toggle ρ .t) = -F ρ) :
    row G l Y Z q F = 0 := by
  let f := flipAt (patch G q true (Z .t))
  let T (p : V → Bool) := mark (state G Y p q) * F (phase Z p q)
  have k (p) : T (f p) = (-1) * T p := by
    by_cases j : state G Y p q
    · have u : state G Y (f p) q ∧ phase Z (f p) q = toggle (phase Z p q) .t :=
        RimShell.rewire a j e
      simp [T,u.2,h,mark,j,u.1]
    have m : ¬state G Y (f p) q := by
      intro t
      have g : state G Y (f (f p)) q := (RimShell.rewire a t e).1
      exact j (by simpa only [f,AgreeSwitch.twice] using g)
    simp [T,mark,j,m]
  have u := IndependentFields.reindex (cube_nodup n)
    (AgreeSwitch.twice (patch G q true (Z .t))) (fun _ => inside G _ b) T
  change acc (switchCube l) (fun p => T (f p)) = _ at u
  simp only [k] at u
  rw [factor,Int.neg_one_mul] at u
  change acc (switchCube l) T = 0
  omega

end Xinghan.Joint.RootSignal
