import FourteenTenSlicesFrame

/-! 同一完整方向组在十个起读位置等重。每格都来自逐点指定的真实着色，两个跨时刻传递式在每个原顶点上成立。 -/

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

noncomputable def size (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) (i : Time) :=
  mass G l (frame Y i) (frame Z i) (signs ρ i)

noncomputable def grid (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (x : V) (c : Color) :=
  cell G l (frame Y i) (frame Z i) (signs ρ i) x c

theorem constant (F : Time → Int) (e : ∀ i, F i = F (i+1)) (i : Time) :
    F i = F 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have k : (i.castSucc : Time) + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add]
      change (i.val + 1)%10 = i.val + 1
      omega
    rw [← k,← e,ih]

theorem uniform (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) (i : Time) :
    size (cut G v) l Y Z ρ i = mass (cut G v) l Y Z ρ := by
  have k (j : Time) : size (cut G v) l Y Z ρ j = size (cut G v) l Y Z ρ (j+1) := by
    have f := PulseMass.once n (view w (j+1)) d (fringeAt a (j+1)) (signs ρ (j+1))
    rw [step,step,signStep] at f
    exact f.symm
  rw [constant _ k i]
  simp only [size,start,init]

theorem pass (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) (i : Time) (x : V) :
    grid (cut G v) l Y Z ρ i x cD = grid (cut G v) l Y Z ρ (i+1) x cB ∧
    grid (cut G v) l Y Z ρ i x cB = grid (cut G v) l Y Z ρ (i+1) x cC := by
  have b := PulseMass.first n (view w (i+1)) d (fringeAt a (i+1)) (signs ρ (i+1)) x
  have c := PulseMass.second n (view w (i+1)) d (fringeAt a (i+1)) (signs ρ (i+1)) x
  rw [step,step,signStep] at b c
  exact ⟨b.symm,c.symm⟩

end Xinghan.Joint.TenSlices
