import FourteenTenSlicesCounts

/-! 恢复固定物理顶点的位置。五个外圈顶点和五个第三点在相应一层都只有一种颜色，它们不能承担四种颜色同时不过半的分歧。 -/

namespace Xinghan.Joint.TenSlices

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

def localSeat (i : Time) (j : Seat) := atSeat (back (index i)) j

theorem physical (Y : Seat → V) (i : Time) (j : Seat) :
    frame Y i (localSeat i j) = Y j :=
  congrArg Y (redo _ _)

theorem atD (i : Time) (j : Seat) : localSeat i j = .t ↔ outer j i := by
  rw [← Ten.outer_index]
  change localSeat i j = .t ↔ j = atSeat (index i) .t
  constructor
  · intro e
    exact (redo (index i) j).symm.trans (congrArg (atSeat (index i)) e)
  intro e
  rw [e]
  exact undo _ _

theorem edgeD (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (j : Seat) :
    grid G l Y Z ρ i (Y j) cD = if outer j i then size G l Y Z ρ i else 0 := by
  have k := PulseMass.boundary l (frame Y i) (frame Z i) (signs ρ i) G (localSeat i j)
  simp only [physical,atD] at k
  exact k

theorem rim (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (j : Seat) :
    ∃ c, grid G l Y Z ρ i (Y j) c = size G l Y Z ρ i := by
  let k := localSeat i j
  let c := (beyond .p k,beyond .r k)
  refine ⟨c,?_⟩
  have t (p q) (e : live G (frame Y i) (frame Z i) (signs ρ i) p q) :
      (p (Y j),q (Y j)) = c := by
    have f := RimShell.rim e.1 (localSeat i j)
    rw [physical] at f
    exact f
  rw [grid,PulseMass.known l t,ite_eq_left rfl]
  rfl

theorem shell (a : fringe G Y Z) (l : List V) (ρ : Seat → Bool) (i : Time) (j : Seat) :
    ∃ c, grid G l Y Z ρ i (Z j) c = size G l Y Z ρ i := by
  have h := PulseMass.outerPoint (fringeAt a i) l (signs ρ i) (localSeat i j)
  rw [physical] at h
  exact ⟨_,h⟩

def interior (Y Z : Seat → V) (x : V) := (∀ j, x ≠ Y j) ∧ ∀ j, x ≠ Z j

theorem excluded (a : fringe G Y Z) (h : size G l Y Z ρ i₀ = N) (m : 0 < N)
    (k : splitAt (grid G l Y Z ρ) N i₀ x) : interior Y Z x := by
  have b : ¬∃ c, grid G l Y Z ρ i₀ x c = size G l Y Z ρ i₀ := by
    rintro ⟨c,u⟩
    have g := k c
    omega
  constructor
  · intro j e
    subst x
    exact b (rim G l Y Z ρ i₀ j)
  intro j e
  subst x
  exact b (shell a l ρ i₀ j)

end Xinghan.Joint.TenSlices
