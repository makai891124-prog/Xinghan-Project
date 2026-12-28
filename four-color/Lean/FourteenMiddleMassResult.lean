import FourteenMiddleMassTop

/-! 剔去首尾四层，只保留两侧各至少两张面的选择。给出无分类的精确阈值和已知的非严格界。 -/

namespace Xinghan.Joint.MiddleMass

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

open FirstMass (base hits bill low)

noncomputable def core (l : List V) (fs : List (Face V)) (Y : Seat → V) :=
  acc (parts fs) fun ts =>
    if 2 ≤ ts.length ∧ ts.length + 2 ≤ fs.length then signedAt l Y ts else 0

noncomputable def cost (l : List V) (fs : List (Face V)) :=
  5 * ((fs.length : Int) - 3) * base l fs

theorem decomposition (w : Completion.scene G s v Y fs) :
    mass (s.erase v) fs (minority Y) = low (s.erase v) fs Y + core (s.erase v) fs Y := by
  rw [← first,core,acc,acc,← sum_add]
  apply SignedSum.change
  intro ts m
  change signedAt _ _ _ = start _ _ _ + _
  unfold start
  split <;> split
  · omega
  · rw [Int.add_zero]
  · rw [Int.zero_add]
  · rw [signedAt,top w (SignedSum.selected.mp m) (by omega)]
    omega

theorem exact (w : Completion.scene G s v Y fs) :
    4 * core (s.erase v) fs Y = cost (s.erase v) fs + 4 * mass (s.erase v) fs (minority Y) := by
  have a := FirstMass.exact w
  rw [decomposition w,cost]
  have h : 5 * ((fs.length : Int) - 3) * base (s.erase v) fs =
      -(5 * (3 - (fs.length : Int)) * base (s.erase v) fs) := by grind only
  omega

theorem nonstrict (w : Completion.scene G s v Y fs) :
    cost (s.erase v) fs ≤ 4 * core (s.erase v) fs Y := by
  have k : 0 ≤ mass (s.erase v) fs (minority Y) := by
    rw [MarkedFaces.expand]
    apply SignedSum.nn
    intro p _
    exact Int.mul_nonneg (marked _) (MarkedFaces.nonnegative
      (MarkedFaces.disk_support w) (w.supp.1.erase v) p)
  rw [exact w]
  omega

theorem disk (w : Completion.scene G s v Y fs) :
    DoubleUse G v ↔ cost (s.erase v) fs < 4 * core (s.erase v) fs Y := by
  rw [MarkedFaces.criterion w,exact w]
  omega

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs →
  cost (s.erase v) fs < 4 * core (s.erase v) fs Y

theorem four_iff : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  exact ⟨fun h V G s v Y fs w => (disk w).mp (h V G s v Y fs w),
    fun h V G s v Y fs w => (disk w).mpr (h V G s v Y fs w)⟩

end Xinghan.Joint.MiddleMass
