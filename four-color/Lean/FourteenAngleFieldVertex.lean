import FourteenAngleFieldLift

/-! 若真实边上的两个角全部一致，顶点报告沿每条边的差一致。用一处外边界基准消去共同的翻转。 -/

namespace Xinghan.Joint.AngleField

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open IndependentFields (shift translate member)
open KernelThreads (tied)
open Probes (character)
open PairReading (read)
variable {t₀ : V → Bool} {χ : (V → Bool) → Int}

open Alternating (form realizes)
variable {f₁ : Face V} {D' : List (Edge V)}

open FacePair (flip)
open AdjacencySum (presents)
open TriangleMass (number)

open TriangleRatio (free)
open FaceExpansion (weight signed partition)
variable {f₂ : Face V}

open IndependentFields (completions)
open FiveMoment (level minority)
open FiveProbes (five)
open Xinghan.Shadow (next)
variable {F₁ : (V → Bool) → Int}

open Xinghan.Fixed (pos)
open Xinghan.Shadow (atSeat)
open TriangleRatio (fixedEdge)
open MarkedFaces (fixedPairs edgeSum)
variable {us vs : List (Face V)} {i₁ i₂ i₃ : Seat}


open DiskDual (diff)
open CornerSum (Weave along)
open KernelThreads (family weave fields corner pattern)
variable {I R : Type} {χ₁ : R → Int} {π : R → Bool}
  {φ : I → V → Bool} {ψ : I → V → V → Int}
  {C₀ : Weave R V fs D} {ρ τ : Seat → Bool}

open OuterKernel (trace)
variable {P₀ Q₀ : V → V → V → Prop}

open CornerPath (Slot joined value classes)
open CornerPath.Slot (first last)
variable {i₀ j₀ k₀ : Slot V} {A₀ B₀ : Slot V → Bool} {os : List (Slot V)}

variable {M N : Weave Bool V fs D} {V₀ : Type} {v₀ : V₀} {j₁ : Seat}

def sameOn (G : Graph V) (M N : Weave Bool V fs D) :=
  ∀ x y, G.edge x y → M.first x y = N.first x y ∧ M.last x y = N.last x y

theorem fixed {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

theorem from_xor {a b : Bool} (t : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem vertex (w : Completion.scene G s v Y fs)
    (a : represents (cut G v) Y M p) (b : represents (cut G v) Y N q)
    (h : sameOn (cut G v) M N) (i : p ∈ switchCube (s.erase v))
    (k : q ∈ switchCube (s.erase v)) : p = q := by
  let t := fun x => p x ^^ q x
  have e (x y) (m : (cut G v).edge x y) : t x = t y := by
    apply fixed
    rw [a.2 _ _ m,b.2 _ _ m,(h _ _ m).1,(h _ _ m).2]
  have n := (CutPath.actual w .p).2
  have r := (cut G v).symm (w.wheel.edge .p)
  have z : t (Y .p) = false := by
    have g := (h _ _ r).2
    rw [(M.outside _ _ n).2,(N.outside _ _ n).2] at g
    simp [t,a.1,b.1,g]
  funext x
  by_cases u : x ∈ s.erase v
  · exact from_xor ((TriangleMass.connected (FiveProbes.network w)
      (FiveProbes.active w) t e u (OuterKernel.rim w .p)).trans z)
  rw [cube_off i u,cube_off k u]

def agree (M N : Weave Bool V fs D) (x y : V) :=
  M.first x y = N.first x y ∧ M.last x y = N.last x y

theorem swap (h : agree M N x y) : agree M N y x := by
  unfold agree at h ⊢
  by_cases t : link D x y
  · rwa [(M.cross _ _ t).1,(M.cross _ _ t).2,(N.cross _ _ t).1,(N.cross _ _ t).2] at h
  rw [(M.stay _ _ t).1,(M.stay _ _ t).2,(N.stay _ _ t).1,(N.stay _ _ t).2] at h
  exact h.symm

end Xinghan.Joint.AngleField
