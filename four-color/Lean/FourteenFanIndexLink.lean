import FourteenFanWindingResult

/-! 在单中心上，将面和精确写回有重数的对边表。 -/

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

noncomputable def value (A : Time → V → Color → Int) (N : Int) (y z : V) :=
  winding (heavy A N y) (heavy A N z)

theorem corners (A : Time → V → Color → Int) (N : Int) (x : V) (t : tri G u y z) :
    total (around x (u,y,z)) (value A N) = across A N (fun w => w = x) u y z ∧
    ((around x (u,y,z)).length : Int) = mark (hit (fun w => w = x) u y z) := by
  have b : u ≠ y := fun h => G.irr y (h ▸ t.1)
  have c : y ≠ z := fun h => G.irr z (h ▸ t.2.1)
  have d : z ≠ u := fun h => G.irr u (h ▸ t.2.2)
  by_cases p : u = x
  · subst x
    simp [around,traceAt,total,hit,mark,across,piece,FanWinding.radial,FanWinding.around3,
      turnSum,value,b.symm,d]
    omega
  by_cases q : y = x
  · subst x
    simp [around,traceAt,total,hit,mark,across,piece,FanWinding.radial,FanWinding.around3,
      turnSum,value,b,c.symm]
    omega
  by_cases r : z = x
  · subst x
    simp [around,traceAt,total,hit,mark,across,piece,FanWinding.radial,FanWinding.around3,
      turnSum,value,c,d.symm]
    omega
  simp [around,traceAt,total,hit,mark,across,piece,FanWinding.radial,FanWinding.around3,p,q,r]

theorem relate (A : Time → V → Color → Int) (N : Int) (x : V)
    (h : ∀ f ∈ fs, tri G f.1 f.2.1 f.2.2) :
    total (linkTable fs x) (value A N) = add_faces fs (across A N (fun w => w = x)) ∧
    ((linkTable fs x).length : Int) = FanWinding.size fs (fun w => w = x) := by
  induction fs with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨u,y,z⟩ := f
    specialize ih fun f m => h _ (List.mem_cons_of_mem _ m)
    have t : tri G u y z := h _ List.mem_cons_self
    rw [table_cons,total_append,List.length_append,Int.natCast_add,ih.1,ih.2,
      (corners A N x t).1,(corners A N x t).2]
    simp [FanWinding.size,MirrorFace.mass,add_faces]

end Xinghan.Joint.FanIndex
