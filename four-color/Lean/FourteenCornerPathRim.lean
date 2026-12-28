import FourteenCornerPathBasic

/-! 两处边界全核恒同当且仅当存在一条逐角连接的路径。分开时用路径可达性的指示函数构造一份区分报告。 -/

namespace Xinghan.Joint.CornerPath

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

theorem transport (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D)
    (h : joined fs D (Slot.base x) (Slot.base y)) : tied D x y := by
  intro p a
  obtain ⟨ψ,t⟩ := KernelThreads.simultaneous (φ := family D) w j d u c (fun i => i.property)
  exact congrFun (constant (weave t) h) ⟨p,a⟩

theorem boundary (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) (i k : Seat) :
    tied D (Y i) (Y k) ↔ joined fs D (Slot.base (Y i)) (Slot.base (Y k)) := by
  refine ⟨fun h => ?_,transport w j d u c⟩
  let g := fun P : Slot V → Prop => decide (P (Slot.base (Y k)))
  obtain ⟨p,a,t⟩ := OuterKernel.boundary (classes fs D) g w j d u c
  have e := (t i).symm.trans ((h p a).trans (t k))
  change decide (joined fs D (Slot.base (Y i)) (Slot.base (Y k))) =
    decide (joined fs D (Slot.base (Y k)) (Slot.base (Y k))) at e
  rwa [decide_eq_true (joined.refl _),decide_eq_true_iff] at e

noncomputable def surface (G : Graph V) (v : V) (l : List V) (D : List (Edge V)) :=
  BoundaryParity.keep (AdjacencySum.edges (cut G v) l) D

theorem from_faces (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    let E := AdjacencySum.edges (cut G v) (s.erase v)
    let D := surface G v (s.erase v) (ts.flatMap sides)
    presents (cut G v) E ∧ simple E ∧ D.Sublist E ∧ closed D ∧
    ∀ p, kernel (ts.flatMap sides) p ↔ kernel D p := by
  let E := AdjacencySum.edges (cut G v) (s.erase v)
  have h : Supports (cut G v) (s.erase v) := cut_support w.supp
  have j : presents (cut G v) E := AdjacencySum.present h
  have d : simple E := AdjacencySum.once h.1 _
  have k := (SmallControl.sides_once w.wheel w.shortest).sublist (BoundaryParity.side_sub u)
  have r : ts.flatMap sides ⊆ CornerSum.both E :=
    fun _ i => CornerSum.extends_edges w j ((BoundaryParity.side_sub u).subset i)
  have a := BoundaryParity.conserved d k r
  exact ⟨j,d,BoundaryParity.sub _ _,(a ones).mp (BoundaryParity.each ts),fun _ => a _⟩

end Xinghan.Joint.CornerPath
