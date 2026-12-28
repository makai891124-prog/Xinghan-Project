import FourteenHalfWindowGap

/-! 两个严格 D 多数的邻点，在中心的五个 AB 层恰有一个未被覆盖的时刻。使用逐项正整数计数确定其唯一性。 -/

namespace Xinghan.Joint.HalfWindow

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

def hole (A : Time → V → Color → Int) (N : Int) (x y : V) (t : Time) :=
  ∀ i, ab A N x i ∧ splitAt A N i y ↔ i = t

theorem unique (U : Time → Prop) (z : dial (fun i => mark (U i)) = 1) (t : Time) (u : U t)
    (i : Time) : U i ↔ i = t := by
  have s (j) : dial (fun i => mark (i = j)) = 1 := by
    unfold dial
    rw [SignCube.sum_single (show (List.finRange 10).Nodup by decide) (List.mem_finRange j)]
    · simp [mark]
    intro i _ k
    simp [mark,k]
  refine ⟨fun k => Classical.byContradiction fun p => ?_,fun e => e.symm ▸ u⟩
  have b : dial (fun j => mark (j = i) + mark (j = t)) ≤ dial (fun j => mark (U j)) := by
    refine PhaseMass.mono fun j _ => ?_
    by_cases m : j = i
    · subst j
      simp [mark,p,k]
    by_cases d : j = t
    · subst j
      simp [mark,m,u]
    rw [show mark (j = i) = 0 from by simp [mark,m],
      show mark (j = t) = 0 from by simp [mark,d],Int.zero_add]
    exact marked _
  rw [NearSplit.plus,s,s,z] at b
  omega

theorem hole_of_two (a : table G Y N A) (r : alternating A N x) (e : G.edge x y)
    (h : dial (hits A N y) = 2) : ∃ t, hole A N x y t := by
  have k := NearSplit.account a r e
  have m : dial (skips A N x y) = 1 := by omega
  obtain ⟨i,u⟩ := NearSplit.miss a r e
  exact ⟨i,unique (fun j => ab A N x j ∧ splitAt A N j y) m i u⟩

end Xinghan.Joint.HalfWindow
