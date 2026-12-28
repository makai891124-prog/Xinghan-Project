import FourteenRootSignalLocal

/-! 其余四位可任作分组。每组中第五位造成的带符号差额，可精确定位到同号根路。二点相关给出必须接回外圈的实现数下界。 -/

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


theorem observe (n : l.Nodup) (a : fringe G Y Z)
    (h : ∀ ρ, F (toggle ρ .t) = F ρ) :
    value G l Y Z (fun ρ => FiveMoment.spin (ρ .t) * F ρ) =
    pinned G l Y Z (fun ρ => FiveMoment.spin (ρ .t) * F ρ) := by
  apply localize n a
  intro ρ
  rw [h]
  simp only [toggle, ite_true]
  cases ρ .t <;> simp [FiveMoment.spin]

theorem pair (n : l.Nodup) (a : fringe G Y Z) (i : Seat) (e : i ≠ .t) :
    -total G l Y Z ≤ value G l Y Z (product [.t,i]) ∧
      value G l Y Z (product [.t,i]) ≤ total G l Y Z := by
  apply bounds n a
  · intro ρ
    simp only [product, toggle, ite_true, ite_eq_right e]
    cases ρ .t <;> cases ρ i <;> decide
  intro ρ
  simp only [product]
  cases ρ .t <;> cases ρ i <;> decide

theorem detected (n : l.Nodup) (a : fringe G Y Z)
    (h : ∀ ρ, F (toggle ρ .t) = -F ρ) (e : value G l Y Z F ≠ 0) :
    ∃ p ∈ switchCube l, ∃ q ∈ switchCube l, state G Y p q ∧
      (patch G q true (Z .t) (Y .q) ∨ patch G q true (Z .t) (Y .s)) ∧
      F (phase Z p q) ≠ 0 := by
  refine Classical.byContradiction fun u => e ?_
  rw [localize n a h]
  refine SignedSum.zero fun q j => ?_
  by_cases m : rooted G Y q (Z .t)
  · have v : row G l Y Z q F = 0 := by
      refine SignedSum.zero fun p k => ?_
      by_cases b : state G Y p q
      · have f : F (phase Z p q) = 0 := Classical.byContradiction fun g =>
          u ⟨p,k,q,j,b,(RimShell.endpoint b).mp m,g⟩
        simp [f]
      simp [mark,b]
    simp [v]
  simp [mark,m]

end Xinghan.Joint.RootSignal
