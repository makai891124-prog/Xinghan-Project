import FourteenOneTriangleEdge

/-! 任一面和它的补表配对时，补表在五个位置上都不能出现四比一的读数。 -/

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

noncomputable def hit (D : List (Edge V)) (Y : Seat → V) (i : Seat) :=
  mark (tied D (Y i) (Y (next i)))

theorem zero (w : Completion.scene G s v Y fs) (d : divide fs [f₁] us) :
    singles (us.flatMap sides) Y = 0 := by
  have m := (left_sub d).subset (List.mem_cons_self)
  have z (i : Seat) : ¬single (us.flatMap sides) Y (next i) := by
    intro a
    exact diagonal w m i (by simpa using ComplementRim.lock w (BoundaryMass.symm d) a)
  have k (i : Seat) : ¬single (us.flatMap sides) Y i := by
    rw [← Xinghan.Shadow.cycle i]
    exact z _
  simp [singles,five,mark,k]

theorem toward (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) (i : Seat) :
    single (sides f₁) Y (next i) ↔
      ¬tied (sides f₁) (Y i) (Y (next i)) ∧
      ¬tied (sides f₁) (Y (next i)) (Y (next (next i))) := by
  have n (o : Seat) : o ≠ next o := by cases o <;> intro h <;> contradiction
  constructor
  · intro h
    exact ⟨fun a => n i (h i fun p m => (a p m).symm),
      fun a => n _ (h _ a).symm⟩
  rintro ⟨a,b⟩ j t
  apply Classical.byContradiction
  intro l
  have k := TopLayer.near w (edge w u (fun h => l (CutPath.rim_inj w.wheel h).symm) t)
  rcases k with rfl | r
  · exact b t
  have e : i = j := by cases i <;> cases j <;> first | rfl | contradiction
  subst j
  exact a fun p m => (t p m).symm

theorem per_seat (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) (i : Seat) :
    signal (sides f₁) Y (next i) + hit (sides f₁) Y i + hit (sides f₁) Y (next i) = 1 := by
  have t (a : tied (sides f₁) (Y i) (Y (next i)))
      (b : tied (sides f₁) (Y (next i)) (Y (next (next i)))) : False :=
    diagonal w u i fun p m => (a p m).trans (b p m)
  simp only [signal,toward w u,hit,mark]
  split <;> split <;> split <;> grind only

end Xinghan.Joint.OneTriangle
