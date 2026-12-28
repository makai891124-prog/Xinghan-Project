import FourteenOneTriangleResult

/-! 一张面给出的四比一权有两个精确值。按空项中五处恒同的实现数为单位，分别占四分之五和四分之六。 -/

namespace Xinghan.Joint.FirstMass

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

open OneTriangle (hit)

noncomputable def base (l : List V) (fs : List (Face V)) := size l (fs.flatMap sides)

noncomputable def hits (Y : Seat → V) (f : Face V) := five (hit (sides f) Y)

noncomputable def bill (l : List V) (Y : Seat → V) (f : Face V) :=
  localWeight l [f] (minority Y)

theorem raw (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) :
    weight (s.erase v) [f₁] = 4 * base (s.erase v) fs := by
  have nd := w.supp.1.erase v
  have k := LayerBudget.single nd (LayerBudget.scene w _ u)
  rw [LayerBudget.empty _ nd,RimSpace.sixteen w] at k
  unfold base
  omega

theorem fixed (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) :
    4 * bill (s.erase v) Y f₁ = (5 + hits Y f₁) * base (s.erase v) fs := by
  have h := BoundaryMass.factors w (List.singleton_sublist.mpr u)
  unfold adjustedWeight at h
  rw [OneTriangle.all_hits w u,raw w u] at h
  unfold bill hits
  rw [SingleSeat.exact w (List.singleton_sublist.mpr u)]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at h ⊢
  rcases OneTriangle.states w u with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at h ⊢ <;> omega

theorem all_plain (w : Completion.scene G s v Y fs) :
    constantWeight (s.erase v) [] Y = base (s.erase v) fs := by
  rw [← RimSpace.joint_faces w]
  simp [RimSpace.joint,base,size,RimSpace.zero_kernel]

theorem empty (w : Completion.scene G s v Y fs) :
    localWeight (s.erase v) [] (minority Y) = 5 * base (s.erase v) fs := by
  have r (i) : single [] Y i :=
    fun j t => CutPath.rim_inj w.wheel (RimSpace.empty_tied.mp t).symm
  rw [SingleSeat.exact w (List.nil_sublist fs),all_plain w]
  simp [singles,five,mark,r]

end Xinghan.Joint.FirstMass
