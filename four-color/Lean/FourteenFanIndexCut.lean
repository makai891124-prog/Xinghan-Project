import FourteenFanIndexLink

/-! 在一个指定的 AB 层剪开五圈。正反两次经过同一缺口的贡献互相抵消。 -/

namespace Xinghan.Joint.FanIndex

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

open FanWinding (core hit across piece)
variable {L : V → Time}

def distance (i j : Time) : Int := ((j.val : Int) - i.val) % 10

theorem turn (a : table G Y N A) (r : alternating A N x)
    (h : ab A N x i₀) (p : ab A N x j₀) :
    distance i₀ (j₀+2) - distance i₀ j₀ =
      2 - 10 * mark (j₀+2 = i₀) := by
  have b : i₀.val % 2 = j₀.val % 2 := by
    have u := NearSplit.separate (x := x) (i₀ := 0) a
    rcases (TightSlots.parity a r _).mp h with ⟨g,k⟩|⟨g,k⟩ <;>
      rcases (TightSlots.parity a r _).mp p with ⟨f,e⟩|⟨f,e⟩ <;> grind only
  unfold distance mark
  split <;> simp only [Fin.ext_iff,Fin.val_add,show ((2 : Time).val) = 2 from rfl] at * <;> omega

noncomputable def flux (L : V → Time) (i : Time) (y z : V) :=
  mark (L y = i ∧ L y = L z + 2) - mark (L z = i ∧ L z = L y + 2)

def offset (L : V → Time) (i : Time) (y : V) := distance i (L y)

theorem plus (a : table G Y N A) (r : alternating A N x)
    (b : G.edge x y) (c : G.edge x z)
    (h : hole A N x y (L y)) (k : hole A N x z (L z))
    (e : L z = L y + 2) (g : ab A N x i₀) :
    2 * value A N y z + 3 * FanField.gradient (offset L i₀) y z = 30 * flux L i₀ y z := by
  have t := turn a r g (((h _).mpr rfl).1)
  rw [e] at k
  simp only [value,TightSlots.slope a r b c h k,FanField.gradient,offset,flux,e,
    (TightSlots.unequal (L y)).2.1.symm,and_false,and_true,mark] at *
  grind only

end Xinghan.Joint.FanIndex
