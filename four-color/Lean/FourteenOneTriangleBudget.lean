import FourteenOneTriangleOpposite

/-! 一张面最多锁住边界的一对，至少留下三个能独取一位的位置。 -/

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

theorem outside (w : Completion.scene G s v Y fs) (h : ¬touches f₁ (Y o)) :
    single (sides f₁) Y o := by
  intro i a
  apply (CutPath.rim_inj w.wheel)
  apply Classical.byContradiction
  intro e
  exact h (included a (Ne.symm e))

theorem two_seats (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) (o : Seat) :
    1 ≤ signal (sides f₁) Y o + signal (sides f₁) Y (next (next o)) := by
  have a : ¬ (touches f₁ (Y o) ∧ touches f₁ (Y (next (next o)))) := by
    rintro ⟨h,k⟩
    apply diagonal w u o
    have n : Y o ≠ Y (next (next o)) := fun e => ComplementRim.two _ (CutPath.rim_inj w.wheel e)
    apply (link_iff (w.supp.1.erase v) (LayerBudget.scene w _ u) n).mpr
    obtain ⟨i,j,l⟩ := f₁
    simp only [touches] at h k
    simp [link,sides]
    grind only
  by_cases k : touches f₁ (Y o)
  · have b := outside (f₁ := f₁) (o := next (next o)) w (fun m => a ⟨k,m⟩)
    simp only [signal,mark,b,ite_true]
    split <;> omega
  simp only [signal,mark,outside w k,ite_true]
  split <;> omega

theorem three (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) :
    3 ≤ singles (sides f₁) Y := by
  have a := two_seats w u .p
  have b := two_seats w u .q
  have c := two_seats w u .r
  have d := two_seats w u .s
  have e := two_seats w u .t
  change 3 ≤ five (signal (sides f₁) Y)
  simp only [next] at a b c d e
  unfold five
  omega

theorem budget (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) :
    singles (sides f₁) Y + 2 * five (hit (sides f₁) Y) = 5 := by
  have a := per_seat w u .p
  have b := per_seat w u .q
  have c := per_seat w u .r
  have d := per_seat w u .s
  have e := per_seat w u .t
  change five (signal (sides f₁) Y) + 2 * five (hit (sides f₁) Y) = 5
  simp only [next] at a b c d e
  unfold five
  omega

end Xinghan.Joint.OneTriangle
