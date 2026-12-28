import FourteenFanIndexPass

/-! 当对边总数为奇数，或者有更复杂的邻点，或者同一方向的五个连续时隙全被占用。 -/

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

theorem unit (a : table G Y N A) (h : Surface G.edge Y fs) (r : core G A N x)
    (o : (linkTable fs x).length % 2 = 1) :
    5 ≤ (linkTable fs x).length ∧ ∃ dir, passes fs A N x dir := by
  have q := (relate A N x (fs := fs) h.1).2
  have t := FanWinding.law a h (FanWinding.one r)
  exact ⟨by omega,complete a h r (by omega)⟩

def broad (G : Graph V) (A : Time → V → Color → Int) (N : Int) (x : V) :=
  ∃ y, G.edge x y ∧ ((∃ i, forked A N i y) ∨ 5 ≤ frequency A N y)

theorem choice (a : table G Y N A) (r : alternating A N x) :
    broad G A N x ∨ core G A N x := by
  by_cases b : broad G A N x
  · exact .inl b
  refine .inr ⟨r,fun y e => ?_⟩
  have k : regular A N y := fun i g => b ⟨y,e,.inl ⟨i,g⟩⟩
  refine ⟨e,k,?_⟩
  exact (HalfWindow.gap a r e k).resolve_right fun t => b ⟨y,e,.inr t⟩

theorem fan (a : table G Y N A) (h : Surface G.edge Y fs) (r : alternating A N x)
    (o : (linkTable fs x).length % 2 = 1) :
    broad G A N x ∨ (5 ≤ (linkTable fs x).length ∧ ∃ dir, passes fs A N x dir) :=
  (choice a r).imp_right fun u => unit a h u o

theorem scene (w : Completion.scene G s v Y fs) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) (s.erase v) Y Z ρ) :
    let A := grid (cut G v) (s.erase v) Y Z ρ
    let N := mass (cut G v) (s.erase v) Y Z ρ
    (∃ f ∈ fs, ¬core (cut G v) A N f.1 ∧ ¬core (cut G v) A N f.2.1 ∧
      ¬core (cut G v) A N f.2.2 ∧ turnSum A N f.1 f.2.1 f.2.2 ≠ 0) ∧
    (∀ x, alternating A N x → (linkTable fs x).length % 2 = 1 →
      broad (cut G v) A N x ∨ (5 ≤ (linkTable fs x).length ∧ ∃ dir, passes fs A N x dir)) := by
  have b := TenSlices.assemble (cut_support w.supp) w.wheel d a m
  exact ⟨FanWinding.all_centers b w.shortest.1,fun _ r o => fan b w.shortest.1 r o⟩

end Xinghan.Joint.FanIndex
