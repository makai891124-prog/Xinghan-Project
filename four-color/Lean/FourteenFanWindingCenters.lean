import FourteenTightSlotsResult

/-! 任取一簇交替中心。三层邻点已有严格多数，因而不能再做交替中心。 -/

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

def core (G : Graph V) (A : Time → V → Color → Int) (N : Int) (x : V) :=
  alternating A N x ∧ ∀ y, G.edge x y → tightAt G A N x y

def cluster (G : Graph V) (A : Time → V → Color → Int) (N : Int) (S : V → Prop) :=
  ∀ x, S x → core G A N x

variable {S : V → Prop}

theorem inside (a : table G Y N A) (r : alternating A N x) (j : Seat) : Y j ≠ x := by
  intro e
  subst x
  have b (i : Time) : A i (Y j) cD = N ∨ A i (Y j) cD = 0 := by
    rw [a.boundary]
    split <;> simp
  have c := a.pos
  rcases r 0 with h|h
  · have m := h.2.2.2.2
    have k := b (0+1)
    omega
  have m := h.1.2.2.2
  have k := b 0
  omega

theorem apart (a : table G Y N A) (r : core G A N x) (e : G.edge x y) :
    ¬alternating A N y := by
  obtain ⟨i,h⟩ := TightSlots.pick a r.1 (r.2 y e)
  have p := (TightSlots.two a r.1 e h).1
  unfold heavy at p
  have n := a.pos
  intro u
  rcases u (i+2) with k|k
  · have b := k.1.2.2.2
    omega
  have b := k.1.2.2.2
  omega

theorem free (a : table G Y N A) (m : cluster G A N S) (e : G.edge x y) (s : S x) :
    ¬S y := fun t => apart a (m x s) e (m y t).1

theorem three (a : table G Y N A) (r : core G A N x) (t : tri G x y z) :
    winding (heavy A N y) (heavy A N z) = 3 ∨ winding (heavy A N y) (heavy A N z) = -3 :=
  TightSlots.magnitude a r.1 (r.2 y t.1) (r.2 z (G.symm t.2.2)) t.2.1

end Xinghan.Joint.FanWinding
