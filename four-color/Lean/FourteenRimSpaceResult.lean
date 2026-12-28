import FourteenRimSpaceReport

/-! 两侧相对位数之和至多四。达到上界的充要条件是对侧通过检验的读数在此侧均可实现。 -/

namespace Xinghan.Joint.RimSpace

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

theorem exact (w : Completion.scene G s v Y fs) (d : divide fs ts us) :
    degrees (ts.flatMap sides) Y + degrees (us.flatMap sides) Y ≤ 4 ∧
    (degrees (ts.flatMap sides) Y + degrees (us.flatMap sides) Y = 4 ↔
      complete (ts.flatMap sides) (us.flatMap sides) Y) := by
  have a := left_sub d
  have b := left_sub (BoundaryMass.symm d)
  have r := compare (w.supp.1.erase v) (MarkedFaces.disk_support w) (separated w d)
  have k := budget (volume w a) (dual w b) (Alternating.exists_zero _ _) r.1
  refine ⟨k.1,?_⟩
  rw [k.2,r.2]
  constructor
  · intro f ρ t
    obtain ⟨q,m,rfl⟩ := onto w ρ
    exact (match_iff w a).mp (f q m ((silence w b).mpr t))
  exact fun f q _ t => (match_iff w a).mpr (f _ ((silence w b).mp t))

theorem tight_lock (w : Completion.scene G s v Y fs) (d : divide fs ts us)
    (a : degrees (ts.flatMap sides) Y + degrees (us.flatMap sides) Y = 4) (o : Seat) :
    single (ts.flatMap sides) Y (next o) ↔
      tied (us.flatMap sides) (Y o) (Y (next (next o))) := by
  refine ⟨ComplementRim.lock w d,fun k => ?_⟩
  apply SingleSeat.allowed.mp
  apply (exact w d).2.mp a
  intro τ h
  rw [ComplementRim.at_seat,h o _ k]
  omega

end Xinghan.Joint.RimSpace
