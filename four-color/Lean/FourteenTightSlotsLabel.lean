import FourteenTightSlotsAround

/-! 用唯一缺口决定另外四个 AB 层。两个严格 D 多数正好从缺口向后两步、六步处开始。 -/

namespace Xinghan.Joint.TightSlots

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

theorem forced (a : table G Y N A) (r : alternating A N x)
    (h : hole A N x y i₀) (e : G.edge x y)
    (k : ab A N x j₀) (t : j₀+2 ≠ i₀) (g : ¬heavy A N y j₀) :
    heavy A N y (j₀+2) := by
  have m := (NearSplit.again a r _).mp k
  have b := NearSplit.localCount a r e j₀
  have u : ¬(ab A N x (j₀+2) ∧ splitAt A N (j₀+2) y) := fun f => t ((h _).mp f)
  by_cases f : heavy A N y (j₀+2)
  · exact f
  simp [hits,skips,mark,g,m,f] at b
  exact False.elim (u ⟨m,b⟩)

theorem two (a : table G Y N A) (r : alternating A N x)
    (e : G.edge x y) (h : hole A N x y i₀) :
    heavy A N y (i₀+2) ∧ heavy A N y (i₀+2+2+2) := by
  obtain ⟨m,g⟩ := (h _).mpr rfl
  have k : ¬heavy A N y i₀ := by
    unfold heavy
    have f := g cD
    omega
  have b := (NearSplit.again a r i₀).mp m
  have f := forced a r h e m (unequal i₀).1 k
  exact ⟨f,forced a r h e ((NearSplit.again a r _).mp b) (unequal i₀).2.2.1
    ((PulseField.sparse a y _ f).2)⟩

theorem label (a : table G Y N A) (r : alternating A N x)
    (e : G.edge x y) (h : hole A N x y i₀) (j : Time) :
    heavy A N y j ↔ j = i₀+2 ∨ j = i₀+2+2+2 := by
  obtain ⟨b,c⟩ := two a r e h
  refine ⟨fun u => ?_,fun t => t.elim (fun k => k.symm ▸ b) (fun k => k.symm ▸ c)⟩
  have p := NearSplit.starts a r e u
  have z := PulseField.sparse a y
  obtain ⟨m,g⟩ := (h _).mpr rfl
  rcases around a r m p with k|k|k|k|k
  · subst j
    exact False.elim ((z _ u).2 b)
  · exact .inl k
  · have t : j = i₀+2+2+2+2 := by rw [k,SoloClock.returns]
    exact False.elim ((z _ c).2 (t ▸ u))
  · exact False.elim ((z _ b).2 (k ▸ u))
  right
  rw [k,SoloClock.returns]

end Xinghan.Joint.TightSlots
