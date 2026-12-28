import FourteenColorPatchAlter

/-! 若该分量不接五圈，换色后仍是同边界的一份实现。检查哪些第三点能跟着改变。 -/

namespace Xinghan.Joint.ColorPatch

open Classical
open Xinghan.Reduction
open Xinghan.Shadow (Seat)
open Xinghan.Boundary (Color)
open Xinghan.Ten (Time Face)
open Xinghan.Kempe (Walk Two Link paint paint_in paint_out flip swap_proper component_closed)
open Xinghan.Fixed (Wheel switchCube)
open PulseField (cA cB cC cD table)
open RimPhase (state fringe phase)
open TenSlices (frame grid signs)
open SharedTruth (sample)
open IndependentFields (member)
open Chambers (tri)
open SoloClock (ab cd alternating)
open JointSlots (frame3)
open DiamondRead (pair pattern restricted same3)

variable {V : Type} {G : Graph V} {x y z u w v a b c : V} {l s : List V}
  {p q r t : V → Bool} {Y Z : Seat → V} {ρ τ : Seat → Bool} {i j : Time}
  {α β γ : Color} {f g : V → Color} {N : Int} {fs : List (Face V)}

open PhaseSteps (code)

def port (α β : Color) (j : Seat) :=
  (code j false = α ∧ code j true = β) ∨ (code j false = β ∧ code j true = α)

def rim (G : Graph V) (Y : Seat → V) (f : V → Color) (α β : Color) (x : V) :=
  ∃ j, Link G.edge f α β x (Y j)

theorem allowed {j : Seat} {r t : Bool}
    (u : code j r ≠ code j t) (b : code j r = α ∨ code j r = β)
    (c : code j t = α ∨ code j t = β) : port α β j := by
  cases r <;> cases t <;> unfold port <;> grind only

theorem swap_state (b : state G Y p q) (z : ¬rim G Y (pair p q) α β x) :
    let f := paint (pair p q) α β (Link G.edge (pair p q) α β x)
    state G Y (fun y => (f y).1) (fun y => (f y).2) := by
  intro f
  have c (i) : f (Y i) = pair p q (Y i) := paint_out (fun t => z ⟨i,t⟩)
  refine ⟨?_,?_,convert (swap_proper (DiamondRead.proper b.ok) (component_closed _ _ _ _ _))⟩
  · rw [← b.left]
    funext j
    simp [OuterKernel.trace,c,pair]
  rw [← b.right]
  funext j
  simp [OuterKernel.trace,c,pair]

theorem flipped (a : fringe G Y Z) (b : state G Y p q) (d : α ≠ β)
    (z : ¬rim G Y (pair p q) α β x) (j : Seat) :
    let f := paint (pair p q) α β (Link G.edge (pair p q) α β x)
    let η := phase Z (fun y => (f y).1) (fun y => (f y).2)
    (phase Z p q j ≠ η j ↔ Link G.edge (pair p q) α β x (Z j)) ∧
    (Link G.edge (pair p q) α β x (Z j) → port α β j) := by
  intro f η
  have e : pair p q (Z j) = code j (phase Z p q j) := PhaseSteps.read a b j
  have g : f (Z j) = code j (η j) := PhaseSteps.read a (swap_state b z) j
  by_cases k : Link G.edge (pair p q) α β x (Z j)
  · have t : f (Z j) = Kempe.flip α β (pair p q (Z j)) := paint_in k
    have l := k.ends
    have h : pair p q (Z j) ≠ f (Z j) := by
      rw [t]
      rcases l with l|l <;> simp [l,Kempe.flip,d,d.symm]
    rw [e,g] at h
    refine ⟨⟨fun _ => k,fun _ v => h (congrArg (code j) v)⟩,fun _ => allowed h ?_ ?_⟩
    · rw [← e]; exact l
    rw [← g,t]
    rcases l with l|l <;> simp [l,Kempe.flip,d.symm]
  have c : f (Z j) = pair p q (Z j) := paint_out k
  have m : phase Z p q j = η j := by
    unfold η
    cases j <;> simp [phase,c,pair] at *
  simp [m,k]

end Xinghan.Joint.ColorPatch
