import FourteenRimSpaceVolume

/-! 在相对位数和取等时，跨边界的交替配对足以判断能否在本侧同时实现任意报告。 -/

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

def oppositeOK (D : List (Edge V)) (Y : Seat → V) (ρ : Seat → Bool) :=
  ∀ τ, compatible D Y τ → ComplementRim.pair ρ τ % 2 = 0

def complete (D E : List (Edge V)) (Y : Seat → V) :=
  ∀ ρ, oppositeOK E Y ρ → compatible D Y ρ

theorem silence (w : Completion.scene G s v Y fs) (u : us.Sublist fs) :
    silent (s.erase v) (us.flatMap sides) (form (fs.flatMap sides) q) ↔
      oppositeOK (us.flatMap sides) Y (trace Y q) := by
  constructor
  · intro h τ b
    obtain ⟨p,m,k,rfl⟩ := (OuterKernel.faces w u _).mp b
    have f := h p m k
    unfold form phase at f
    rw [ComplementRim.collapse w] at f
    split at f <;> omega
  intro h p m k
  have e := h (trace Y p) (fun _ _ t => t p k)
  unfold form phase
  rw [ComplementRim.collapse w,e,ite_eq_left rfl]

theorem match_iff (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    canMatch (s.erase v) (ts.flatMap sides) (fs.flatMap sides) q ↔
      compatible (ts.flatMap sides) Y (trace Y q) := by
  constructor
  · rintro ⟨p,_,a,b⟩ i j t
    have h := (TopLayer.constant w _).mp b
    have z : shift p q (Y i) = shift p q (Y j) := (h i).trans (h j).symm
    simp only [shift,t p a] at z
    unfold trace
    cases r : p (Y j) <;> simp [r] at z <;> assumption
  intro k
  obtain ⟨p,m,a,r⟩ := (OuterKernel.faces w u _).mp k
  have h (i) : p (Y i) = q (Y i) := congrFun r i
  refine ⟨p,m,a,(TopLayer.constant w _).mpr fun i => ?_⟩
  simp [shift,h]

theorem onto (w : Completion.scene G s v Y fs) (ρ : Seat → Bool) :
    ∃ p ∈ switchCube (s.erase v), trace Y p = ρ := by
  obtain ⟨p,m,h⟩ := cube_matches (s.erase v)
    (fun x => decide (∃ i, x = Y i ∧ ρ i = true))
  refine ⟨p,m,?_⟩
  funext i
  simp [trace,h _ (OuterKernel.rim w i),(CutPath.rim_inj w.wheel).eq_iff]

end Xinghan.Joint.RimSpace
