import FourteenFanWindingAcross

/-! 把三角面的五单位量与对边的三单位量合并。时间五圈的有向绕数带有面数的奇偶性。 -/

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

theorem fifths (fs : List (Face V)) (A : Time → V → Color → Int) (N : Int) (S : V → Prop) :
    add_faces fs (piece A N S) % 5 = 0 := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    obtain ⟨x,y,z⟩ := t
    have g := PulseField.charge A N x y z
    simp only [add_faces,List.map_cons,List.sum_cons,piece] at ih ⊢
    split <;> omega

noncomputable def index (fs : List (Face V)) (A : Time → V → Color → Int)
    (N : Int) (S : V → Prop) := (2 * forward fs A N S - size fs S) / 5

theorem law (a : table G Y N A) (h : Surface G.edge Y fs) (m : cluster G A N S) :
    add_faces fs (piece A N S) = 15 * index fs A N S ∧
    2 * forward fs A N S - size fs S = 5 * index fs A N S ∧
    index fs A N S % 2 = size fs S % 2 ∧
    -size fs S ≤ 5 * index fs A N S ∧ 5 * index fs A N S ≤ size fs S := by
  have z := fifths fs A N S
  have e := sweep a m (fs := fs) h.1
  have d := reduction a h m
  unfold index
  omega

theorem odd (a : table G Y N A) (h : Surface G.edge Y fs) (m : cluster G A N S)
    (o : size fs S % 2 = 1) :
    5 ≤ size fs S ∧ add_faces fs (piece A N S) ≠ 0 ∧
    (size fs S < 15 → add_faces fs (piece A N S) = 15 ∨ add_faces fs (piece A N S) = -15) := by
  have g := law a h m
  omega

theorem even (a : table G Y N A) (h : Surface G.edge Y fs) (m : cluster G A N S)
    (o : size fs S % 2 = 0) (u : size fs S < 10) :
    2 * forward fs A N S = size fs S ∧ add_faces fs (piece A N S) = 0 := by
  have g := law a h m
  omega

theorem five (a : table G Y N A) (h : Surface G.edge Y fs) (m : cluster G A N S)
    (o : size fs S = 5) :
    (forward fs A N S = 5 ∧ add_faces fs (piece A N S) = 15) ∨
    (forward fs A N S = 0 ∧ add_faces fs (piece A N S) = -15) := by
  have g := law a h m
  omega

theorem one (r : core G A N x) : cluster G A N (fun y => y = x) := by
  intro y h
  exact h.symm ▸ r

end Xinghan.Joint.FanWinding
