import FourteenRimParityResult

/-! 仅选一张面，能被全核锁在一起的异点恰是面上的点对。五环无弦使这种锁定只能作用于相邻席。 -/

namespace Xinghan.Joint.OneTriangle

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

open OuterKernel (trace compatible realized full)
open MarkedFaces (localWeight)
open FiveMoment (spin)
variable {p₁ : Seat → Bool} {A B : Seat → Int} {o : Seat} {m b : Bool}

open SingleSeat (single singles plain alone constantWeight score)
open MarkedFaces (surplus mass)
open TopLayer (adjustedWeight)
variable {ts' : List (Face V)} {m₁ m₂ : Int}

open BoundaryMass (divide left_sub)
open SingleSeat (atOne)
variable {σ : Seat → Bool} {i₄ : Seat} {X₀ : List (Face V) × List (Face V)}

open SingleSeat (weightAt)
variable {is js ks : List Seat} {P Q : (V → Bool) → Prop}

open BoundaryMass (gain)
open RimRank (degrees)
open Probes (silent)
variable {L : List (Edge V)} {a₀ b₀ d₀ n₀ : Nat} {ϑ : V → Bool}

open LayerBudget (valid real)

open ComplementRim (signal)
open TopLayer (exterior)
variable {f₃ : Face V}

def touches (f : Face V) (x : V) := x = f.1 ∨ x = f.2.1 ∨ x = f.2.2

theorem isolate (h : ¬touches f₁ x) : kernel (sides f₁) (fun y => decide (y=x)) := by
  intro a
  obtain ⟨i,j,k⟩ := f₁
  simp only [touches,not_or] at h
  simp [row,sides,total,SignedSum.opposite,one,Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2]

theorem included (h : tied (sides f₁) x y) (n : x ≠ y) : touches f₁ x := by
  apply Classical.byContradiction
  intro k
  have a := h _ (isolate k)
  simp [Ne.symm n] at a

theorem link_iff (nd : s.Nodup) (a : valid s f₁) (n : x ≠ y) :
    tied (sides f₁) x y ↔ link (sides f₁) x y := by
  constructor
  · intro t
    have e := included t n
    have k := included (f₁ := f₁) (fun p m => (t p m).symm) (Ne.symm n)
    obtain ⟨i,j,l⟩ := f₁
    simp only [touches] at e k
    simp [link,sides]
    grind only
  intro t
  exact t.elim (LayerBudget.held nd a)
    fun m p k => (LayerBudget.held nd a m p k).symm

theorem edge (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) (h : x ≠ y)
    (t : tied (sides f₁) x y) : (cut G v).edge x y :=
  (FaceExpansion.edge_table w x y).mp (((link_iff (w.supp.1.erase v)
    (LayerBudget.scene w f₁ u) h).mp t).imp
      (fun a => List.mem_flatMap.mpr ⟨_,u,a⟩)
      (fun a => List.mem_flatMap.mpr ⟨_,u,a⟩))

theorem diagonal (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) (i : Seat) :
    ¬tied (sides f₁) (Y i) (Y (next (next i))) := by
  intro h
  have n : Y i ≠ Y (next (next i)) :=
    fun k => ComplementRim.two i (CutPath.rim_inj w.wheel k)
  exact TopLayer.no_chord w i (edge w u n h)

end Xinghan.Joint.OneTriangle
