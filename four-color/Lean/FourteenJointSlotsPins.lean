import FourteenFanIndexResult

/-! 三层邻点上，所有非 A 的对半读数都回到同一个时间缺口。 -/

namespace Xinghan.Joint.JointSlots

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

open SharedTruth (sample)
open TenSlices (frame signs)
open IndependentFields (member)
variable {α β γ δ : Color} {f₀ f₁ f₂ : V → Color}

theorem b_time (a : table G Y N A) (r : alternating A N x) (h : hole A N x y i₀)
    (k : half A N y j₀ cB) : j₀ = i₀ := by
  obtain ⟨j,rfl⟩ := SoloClock.prev j₀
  exact HalfWindow.starts a r h (j₀ := j) (by unfold half; rw [a.start]; exact k)

theorem c_time (a : table G Y N A) (r : alternating A N x) (h : hole A N x y i₀)
    (k : half A N y j₀ cC) : j₀ = i₀ + 1 := by
  obtain ⟨j,rfl⟩ := SoloClock.prev j₀
  rw [b_time a r h (j₀ := j) (by unfold half; rw [a.second]; exact k)]

theorem shared (a : table G Y N A) (r : alternating A N x) (h : hole A N x y i₀)
    (u : half A N y j₀ α) (m : α ≠ cA) :
    (α = cB ∧ j₀ = i₀) ∨ (α = cC ∧ j₀ = i₀+1) ∨ (α = cD ∧ j₀+1 = i₀) := by
  rcases PulseField.colors α with p|p|p|p
  · exact False.elim (m p)
  · subst α; exact .inl ⟨rfl,b_time a r h u⟩
  · subst α; exact .inr (.inl ⟨rfl,c_time a r h u⟩)
  subst α
  exact .inr (.inr ⟨rfl,HalfWindow.starts a r h u⟩)

theorem single (a : table G Y N A) (r : alternating A N x) (h : hole A N x y i₀)
    (u : half A N y j₀ α) (v : half A N y j₀ β) (m : α ≠ cA) (n : β ≠ cA) : α = β := by
  have p := shared a r h u m
  have q := shared a r h v n
  have l := EqualEvents.diff j₀
  have b := HalfWindow.far j₀
  grind only

theorem a_half (a : table G Y N A) (r : alternating A N x) (h : hole A N x y i₀)
    (g : regular A N y) (s : splitAt A N j₀ y) : half A N y j₀ cA := by
  obtain ⟨c,d,t,u,v⟩ := Classical.byContradiction fun k => g j₀ ⟨s,k⟩
  by_cases m : c = cA
  · subst c; exact u
  by_cases n : d = cA
  · subst d; exact v
  exact False.elim (t (single a r h u v m n))

end Xinghan.Joint.JointSlots
