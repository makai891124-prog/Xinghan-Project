import FourteenTwinNumbersCounts

/-! 把同一公式放到五处边界上。A 对应相邻二处，D 对应隔一处的两端，S 只点亮一处。 -/

namespace Xinghan.Joint.TwinNumbers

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

open AngleField (represents readAs sameOn)
open SingleSeat (plain constantWeight)
variable {Λ : Type} {K : List Λ} {a₁ b₁ : Λ} {κ μ : Λ → Bool} {δ : Bool}

open AngleCount (Tag labels coarser realizesAll totalClasses)
open CornerPath (surface)
variable {α β : Tag V}

open InnerCount (loops)
open MarkedFaces (localWeight mass block)
variable {ts₀ : List (Face V)}

open MixedFaces (mixed varies retained amount)
variable {C : Weave Λ V fs D}

open Xinghan.Fixed (Wheel Good)
open Chambers (tri)
variable {i₁' i₂' i₃' : Seat}
variable {P₁ : V → Prop} {ε : Bool} {α₁ β₁ : V → Color}

open AgreeSwitch (admissible part region flipAt)
variable {I₁ : Seat → V}

open WeakBoundary (pairAt)
open Xinghan.Fixed (cube_nodup)
variable {ω : (V → Bool) × (V → Bool)} {R₀ : V → Bool}
  {α₂ β₂ : Bool}

open TwinField (patch total bucket turn accepts)
variable {p₁ q₁ : Seat → Bool}

open SingleSeat (atOne)

def beside (i j : Seat) := atOne i j || atOne (next i) j

def beyond (i j : Seat) := atOne (atSeat i .t) j || atOne (next i) j

def blank : Seat → Bool := fun _ => false

noncomputable def A (G : Graph V) (l : List V) (Y : Seat → V) (i : Seat) :=
  total G l Y (beside i)
noncomputable def Dn (G : Graph V) (l : List V) (Y : Seat → V) (i : Seat) :=
  total G l Y (beyond i)
noncomputable def S (G : Graph V) (l : List V) (Y : Seat → V) (i : Seat) :=
  total G l Y (atOne i)
noncomputable def Z (G : Graph V) (l : List V) (Y : Seat → V) :=
  total G l Y blank

theorem pair_formula (n : Supports (cut G v) l) (w : Wheel G v Y) :
    let a := A (cut G v) l Y
    let d := Dn (cut G v) l Y
    let b := S (cut G v) l Y
    a .s * a .t + d .t * Z (cut G v) l Y = a .q * b .t + b .s * b .p := by
  have m : shift (beside .s) (beside .t) = CrossBalance.mask := by
    funext i
    cases i <;> simp [shift,beside,atOne,next,CrossBalance.mask]
  have h := CrossBalance.four_terms n w m
  have i : turn .p (turn .t (beside .s)) = beyond .t := by
    funext j
    cases j <;> simp [turn,flipAt,beside,beyond,atOne,atSeat,next]
  have j : turn .p (turn .t (beside .t)) = blank := by
    funext j
    cases j <;> simp [turn,flipAt,beside,blank,atOne,next]
  have k : turn .p (beside .s) = fun j => !beside .q j := by
    funext j
    cases j <;> simp [turn,flipAt,beside,atOne,next]
  have b : turn .p (beside .t) = atOne .t := by
    funext j
    cases j <;> simp [turn,flipAt,beside,atOne,next]
  have c : turn .t (beside .s) = atOne .s := by
    funext j
    cases j <;> simp [turn,flipAt,beside,atOne,next]
  have d : turn .t (beside .t) = atOne .p := by
    funext j
    cases j <;> simp [turn,flipAt,beside,atOne,next]
  rw [i,j,k,b,c,d,equal n w (beside .q)] at h
  exact h

end Xinghan.Joint.TwinNumbers
