import FourteenFanWindingLaw

/-! 在中心簇之外清点正面和负面。边界之差二与中心簇的三倍数不合。 -/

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

noncomputable def outside (fs : List (Face V)) (A : Time → V → Color → Int)
    (N : Int) (S : V → Prop) (k : Int) :=
  MirrorFace.mass fs (fun x y z => ¬ hit S x y z ∧ turnSum A N x y z = k)

theorem decompose (fs : List (Face V)) (A : Time → V → Color → Int) (N : Int) (S : V → Prop) :
    add_faces fs (turnSum A N) =
      add_faces fs (piece A N S) + 5 * (outside fs A N S 5 - outside fs A N S (-5)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨x,y,z⟩ := f
    simp only [outside,MirrorFace.mass,add_faces,List.map_cons,List.sum_cons] at ih ⊢
    by_cases p : hit S x y z
    · simp only [piece,mark] at ih ⊢
      simp [p]
      omega
    rcases PulseField.charge A N x y z with g|g|g <;>
      simp only [piece,mark] at ih ⊢ <;> simp [p,g] <;> omega

theorem residual (a : table G Y N A) (h : Surface G.edge Y fs) (m : cluster G A N S) :
    outside fs A N S 5 - outside fs A N S (-5) = 2 - 3 * index fs A N S := by
  have e := decompose fs A N S
  have z := (law a h m).1
  have k := PulseField.integral a h
  omega

theorem elsewhere (a : table G Y N A) (h : Surface G.edge Y fs) (m : cluster G A N S) :
    ∃ f ∈ fs, ¬hit S f.1 f.2.1 f.2.2 ∧ turnSum A N f.1 f.2.1 f.2.2 ≠ 0 := by
  apply Classical.byContradiction
  intro n
  have u : add_faces fs (piece A N S) = add_faces fs (turnSum A N) := by
    unfold add_faces
    apply congrArg List.sum
    apply List.map_congr_left
    intro f b
    change piece _ _ _ _ _ _ = _
    unfold piece
    split
    · rfl
    next z => exact Eq.symm (Classical.byContradiction fun q => n ⟨f,b,z,q⟩)
  have k := (law a h m).1
  have t := PulseField.integral a h
  omega

theorem all_centers (a : table G Y N A) (h : Surface G.edge Y fs) :
    ∃ f ∈ fs, ¬core G A N f.1 ∧ ¬core G A N f.2.1 ∧ ¬core G A N f.2.2 ∧
      turnSum A N f.1 f.2.1 f.2.2 ≠ 0 := by
  obtain ⟨f,b,p,g⟩ := elsewhere a h (S := core G A N) (fun _ m => m)
  exact ⟨f,b,fun u => p (.inl u),fun u => p (.inr (.inl u)),fun u => p (.inr (.inr u)),g⟩

end Xinghan.Joint.FanWinding
