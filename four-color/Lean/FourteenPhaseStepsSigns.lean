import FourteenPhaseStepsReverse

/-! 固定起读点后，每个第三点只有两个候选的完整颜色。五位同时取反，对应于五处各自改用剩下的另一色。 -/

namespace Xinghan.Joint.PhaseSteps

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

def code : Seat → Bool → Color
  | .p, b => (b,!b)
  | .q, b => (!b,b)
  | .r, b => (true,!b)
  | .s, b => (b,b)
  | .t, b => (!b,true)

theorem read (a : fringe G Y Z) (b : state G Y p q) (i : Seat) :
    (p (Z i),q (Z i)) = code i (phase Z p q i) := by
  obtain ⟨u,t,k,m,n⟩ := RimPhase.boundary a b
  cases i <;> simp [code,phase,u,t,k,m,n]

theorem different (i : Seat) (b : Bool) : code i b ≠ code i (!b) := by
  cases i <;> simp [code]

theorem all_five (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (b : state (cut G v) Y p q) :
    ∃ r t, state (cut G v) Y r t ∧
    ∀ i, (p (Z i),q (Z i)) ≠ (r (Z i),t (Z i)) := by
  obtain ⟨r,t,f,g⟩ := reverse w d a (ρ := phase Z p q) ⟨p,q,b,rfl⟩
  refine ⟨r,t,f,fun i => ?_⟩
  rw [read a b,read a f,g]
  exact different _ _

theorem edge (a : fringe G Y Z) (h : feasible G Y Z ρ) (e : G.edge (Z i₁) (Z i₂)) :
    code i₁ (ρ i₁) ≠ code i₂ (ρ i₂) := by
  obtain ⟨p,q,b,rfl⟩ := h
  rw [← read a b,← read a b]
  exact LongChain.read b.ok _ _ e

theorem neighbor (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (h : feasible (cut G v) Y Z ρ) (i : Seat) (e : (cut G v).edge (Z i) (Z (next i))) :
    ρ i = ρ (next i) := by
  have k := edge a h e
  have f := edge a (reverse w d a h) e
  unfold opposite at f
  refine Classical.byContradiction fun z => ?_
  rw [SquareTurn.off z] at k f
  generalize ρ i = x at k f
  cases i <;> cases x <;> simp [code,next] at k f

end Xinghan.Joint.PhaseSteps
