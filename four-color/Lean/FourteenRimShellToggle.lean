import FourteenRimShellDistinct

/-! 若第五位所在的分量碰不到外圈，保持同一幅边界和前一份投影，可以单独改变它。任何由其余四位决定的相对约束都会迫使它接回外圈。 -/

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

def toggle (ρ : Seat → Bool) (j : Seat) : Seat → Bool := fun i =>
  if i = j then !(ρ i) else ρ i

theorem undo (ρ : Seat → Bool) (j : Seat) : toggle (toggle ρ j) j = ρ := by
  funext i
  by_cases h : i = j <;> simp [toggle,h]

theorem rewire (a : fringe G Y Z) (b : state G Y p q) (h : ¬rooted G Y q (Z .t)) :
    let r := flipAt (patch G q true (Z .t)) p
    state G Y r q ∧ phase Z r q = toggle (phase Z p q) .t := by
  let L := patch G q true (Z .t)
  let r := flipAt L p
  have k : state G Y r q := by
    refine ⟨?_,b.right,LongChain.reverse (LongChain.change (LongChain.reverse b.ok) _ _)⟩
    have e : trace Y r = trace Y p := by
      funext i
      have m : ¬L (Y i) := fun n => h ⟨i,n⟩
      simp [r,trace,flipAt,m]
    exact e.trans b.left
  change state G Y r q ∧ phase Z r q = _
  refine ⟨k,?_⟩
  have f := RimPhase.boundary a k
  have g := RimPhase.boundary a b
  have u : L (Z .t) := .start g.2.2.2.2
  have v : r (Z .t) = (!p (Z .t)) := by simp [r,flipAt,u]
  have x : r (Z .p) = p (Z .p) := by simpa using f.1.symm.trans g.1
  have y : r (Z .q) = p (Z .q) := by simpa using f.2.1.symm.trans g.2.1
  have z := f.2.2.2.1.symm.trans g.2.2.2.1
  funext i
  cases i <;> simp [toggle,phase,v,x,y,z]

theorem free (a : fringe G Y Z) (b : state G Y p q) (h : ¬rooted G Y q (Z .t)) :
    ∃ r, state G Y r q ∧ phase Z r q = toggle (phase Z p q) .t := by
  exact ⟨_,rewire a b h⟩

theorem pin (a : fringe G Y Z) (b : state G Y p q)
    (h : ¬feasible G Y Z (toggle (phase Z p q) .t)) : rooted G Y q (Z .t) := by
  refine Classical.byContradiction fun g => ?_
  obtain ⟨r,m,k⟩ := free a b g
  exact h ⟨r,q,m,k⟩

end Xinghan.Joint.RimShell
