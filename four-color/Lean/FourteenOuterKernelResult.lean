import FourteenOuterKernelExtend

/-! 消去成双的共边，在有限顶点表中恢复同一份边界读数。 -/

namespace Xinghan.Joint.OuterKernel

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

def trace (Y : Seat → V) (p : V → Bool) : Seat → Bool := fun i => p (Y i)

def realized (s : List V) (D : List (Edge V)) (Y : Seat → V) (ρ : Seat → Bool) :=
  ∃ p ∈ switchCube s, kernel D p ∧ trace Y p = ρ

def full (s : List V) (D : List (Edge V)) (Y : Seat → V) :=
  ∀ ρ, compatible D Y ρ ↔ realized s D Y ρ

theorem restrict (a : inside s D) (r : ∀ i, Y i ∈ s) (b : kernel D p) :
    realized s D Y (trace Y p) := by
  obtain ⟨q,m,u⟩ := cube_matches s p
  refine ⟨q,m,?_,funext fun i => u _ (r i)⟩
  intro v
  have h : row D (SignedSum.opposite q) v = row D (SignedSum.opposite p) v := by
    apply total_on
    intro x y e
    simp only [SignedSum.opposite,u x (a x y e).1,u y (a x y e).2]
  exact (congrArg (· % 2) h).trans (b v)

theorem necessary (h : realized s D Y ρ) : compatible D Y ρ := by
  obtain ⟨p,_,u,rfl⟩ := h
  exact fun _ _ k => k p u

theorem rim (w : Completion.scene G s v Y fs) (i : Seat) : Y i ∈ s.erase v :=
  ((cut_support w.supp).2 _ _ (w.wheel.edge i)).1

theorem faces (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    full (s.erase v) (ts.flatMap sides) Y := by
  let l := s.erase v
  let E := AdjacencySum.edges (cut G v) l
  let D := ts.flatMap sides
  let B := BoundaryParity.keep E D
  have h : Supports (cut G v) l := cut_support w.supp
  have j : presents (cut G v) E := AdjacencySum.present h
  have d : simple E := AdjacencySum.once h.1 _
  have k : D.Nodup := (SmallControl.sides_once w.wheel w.shortest).sublist (BoundaryParity.side_sub u)
  have r : D ⊆ CornerSum.both E :=
    fun _ i => CornerSum.extends_edges w j ((BoundaryParity.side_sub u).subset i)
  have c : closed B := (BoundaryParity.conserved d k r ones).mp (BoundaryParity.each ts)
  have a (p : V → Bool) : kernel D p ↔ kernel B p := BoundaryParity.conserved d k r _
  intro ρ
  refine ⟨fun t => ?_,necessary⟩
  have e : compatible B Y ρ :=
    fun i l f => t i l fun p m => f p ((a p).mp m)
  obtain ⟨p,b,y⟩ := (extend w j d (BoundaryParity.sub E D) c).mp e
  have i : trace Y p = ρ := funext y
  exact i ▸ restrict (BoundaryParity.supports w u) (rim w) ((a p).mpr b)

end Xinghan.Joint.OuterKernel
