import FourteenJointSignResult

/-! 五次起读可以把任一外沿边放在两端各用一个单独颜色的位置。若没有出口，它的第三点恰好只连这两个边界点。 -/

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

theorem rim (h : state G Y p q) (i : Seat) :
    (p (Y i),q (Y i)) = (beyond .p i,beyond .r i) :=
  Prod.ext (congrFun h.left i) (congrFun h.right i)

theorem apart (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (b : state (cut G v) Y p q) (i j : Seat) : Z i ≠ Y j := by
  obtain ⟨r,t,k,f⟩ := PhaseSteps.all_five w d a b
  intro e
  apply f i
  rw [e,rim b,rim k]

theorem single (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (h : feasible (cut G v) Y Z ρ) (e : (cut G v).edge (Z .s) (Y i₁)) :
    i₁ = .s ∨ i₁ = .t := by
  have t (σ : Seat → Bool) (m : feasible (cut G v) Y Z σ) :
      code .s (σ .s) ≠ (beyond .p i₁,beyond .r i₁) := by
    obtain ⟨p,q,b,rfl⟩ := m
    rw [← PhaseSteps.read a b,← rim b]
    exact LongChain.read b.ok _ _ e
  have x := t ρ h
  have y := t _ (reverse w d a h)
  unfold opposite at y
  generalize ρ .s = z at x y
  cases i₁ <;> cases z <;> simp_all [code,TwinNumbers.beyond, SingleSeat.atOne,atSeat,next]

def exactAt (G : Graph V) (Y Z : Seat → V) (i : Seat) :=
  ∀ j, G.edge (Z i) (Y j) → (j = i ∨ j = next i)

theorem back (h : exactAt G (roll Y) (roll Z) i₁) : exactAt G Y Z (atSeat .r i₁) := by
  intro j e
  obtain ⟨k,rfl⟩ : ∃ k, atSeat .r k = j :=
    ⟨atSeat (Xinghan.Shadow.back .r) j, Xinghan.Shadow.redo _ _⟩
  rcases h k e with m|m
  · exact Or.inl (congrArg _ m)
  subst k
  right
  cases i₁ <;> rfl

theorem tight (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (h : feasible (cut G v) Y Z ρ) : exactAt (cut G v) Y Z .s :=
  fun _ => single w d a h

end Xinghan.Joint.RimShell
