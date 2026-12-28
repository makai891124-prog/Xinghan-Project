import FourteenFanWindingCenters

/-! 只取经过中心的边。内边抵消，五条边界边的权都为零。 -/

namespace Xinghan.Joint.FanWinding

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

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

open PulseField (heavy)
open EqualEvents (forked)
open SoloClock (ab cd alternating)
open Xinghan.Ten (dial dial_one)
variable {i₃ i₄ j₁ j₂ : Time} {F P Q : Time → Int} {c₃ : Color}

open NearSplit (regular skips hits other)
open TenSlices (grid)

open HalfWindow (half hole frequency)

open TightSlots (tightAt)
open PulseField (turnSum)
open Area (add_faces)
variable {S : V → Prop}

noncomputable def radial (A : Time → V → Color → Int) (N : Int) (S : V → Prop) (x y : V) :=
  if S x ∨ S y then winding (heavy A N x) (heavy A N y) else 0

def around3 (W : V → V → Int) (x y z : V) := W x y + W y z + W z x

theorem radial_flip (A : Time → V → Color → Int) (N : Int) (S : V → Prop) :
    Crossing.skew (radial A N S) := by
  intro x y
  unfold radial
  rw [integer_lift.skew (heavy A N x) (heavy A N y)]
  grind only

theorem assemble (fs : List (Face V)) (W : V → V → Int) :
    add_faces fs (around3 W) = total (fs.flatMap sides) W := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨x,y,z⟩
    simp only [add_faces,total,sides,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons,around3] at ih ⊢
    omega

theorem cancel (a : table G Y N A) (h : Surface G.edge Y fs) (m : cluster G A N S) :
    add_faces fs (around3 (radial A N S)) = 0 := by
  rw [assemble,Surgery.side_sum h (radial_flip A N S)]
  have b (j : Seat) : ¬S (Y j) := fun s => inside a (m _ s).1 j rfl
  simp [border,total,radial,b]

def hit (S : V → Prop) (x y z : V) := S x ∨ S y ∨ S z

noncomputable def piece (A : Time → V → Color → Int) (N : Int) (S : V → Prop) (x y z : V) :=
  if hit S x y z then turnSum A N x y z else 0

noncomputable def across (A : Time → V → Color → Int) (N : Int) (S : V → Prop) (x y z : V) :=
  piece A N S x y z - around3 (radial A N S) x y z

theorem reduction (a : table G Y N A) (h : Surface G.edge Y fs) (m : cluster G A N S) :
    add_faces fs (across A N S) = add_faces fs (piece A N S) := by
  have p : add_faces fs (across A N S) =
      add_faces fs (piece A N S) - add_faces fs (around3 (radial A N S)) := by
    clear h
    induction fs with
    | nil => rfl
    | cons t fs ih =>
      simp only [add_faces,List.map_cons,List.sum_cons,across] at ih ⊢
      omega
  rw [p,cancel a h m,Int.sub_zero]

end Xinghan.Joint.FanWinding
