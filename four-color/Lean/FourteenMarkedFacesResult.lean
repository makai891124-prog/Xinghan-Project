import FourteenMarkedFacesSurplus

/-! 不读具体色名的五边界精确公式。每批面的核大小乘二加同值对数，再按面数奇偶交替。 -/

namespace Xinghan.Joint.MarkedFaces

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


theorem linear (s : List V) (ts : List (Face V)) (f g : (V → Bool) → Int) :
    localWeight s ts (fun p => f p + g p) = localWeight s ts f + localWeight s ts g := by
  simp only [localWeight,Int.add_mul,acc,sum_add]

theorem scaled (s : List V) (ts : List (Face V)) (k : Int) (f : (V → Bool) → Int) :
    localWeight s ts (fun p => k * f p) = k * localWeight s ts f := by
  simp only [localWeight,Int.mul_assoc,SignedSum.factor]

theorem read_five (nd : s.Nodup) (ts : List (Face V)) (X Z : Seat → V) :
    localWeight s ts (fun p => five (fun i => PairReading.read (X i) (Z i) p)) =
      weight s ts * five (fun i => edgeSum s ts (X i) (Z i)) := by
  simp only [five,linear,edge_read nd,Int.mul_add]

theorem per_set (nd : s.Nodup) (ts : List (Face V)) (Y : Seat → V) :
    localWeight s ts (surplus Y) =
      2 * (weight s ts * (2 + fixedPairs s ts Y)) := by
  have h : surplus Y = fun p => 4 + 2 * FiveMoment.rim Y p + 2 * FiveMoment.star Y p := by
    funext p
    unfold surplus
    rw [FiveMoment.polar]
    omega
  have k : localWeight s ts (fun _ => 4) = 4 * weight s ts := by
    rw [localWeight,SignedSum.factor]; rfl
  rw [h,linear,linear,k,scaled,scaled]
  have r : localWeight s ts (FiveMoment.rim Y) = _ :=
    read_five nd ts Y (fun i => Y (next i))
  have t : localWeight s ts (FiveMoment.star Y) = _ :=
    read_five nd ts Y (fun i => Y (next (next i)))
  rw [r,t,fixedPairs]
  grind only

noncomputable def adjusted (s : List V) (fs : List (Face V)) (Y : Seat → V) :=
  acc (parts fs) (fun ts => signed s ts * (2 + fixedPairs s ts Y))

theorem exact (w : Completion.scene G s v Y fs) :
    adjusted (s.erase v) fs Y = 4 * mass (s.erase v) fs (minority Y) := by
  have a : mass (s.erase v) fs (surplus Y) = 2 * adjusted (s.erase v) fs Y := by
    rw [mass,adjusted,← SignedSum.factor]
    apply SignedSum.change
    intro ts _
    rw [per_set (w.supp.1.erase v),signed]
    ac_rfl
  rw [recover w] at a
  omega

theorem disk (w : Completion.scene G s v Y fs) :
    DoubleUse G v ↔ 0 < adjusted (s.erase v) fs Y := by
  rw [criterion w,exact w]
  omega

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs → 0 < adjusted (s.erase v) fs Y

theorem four_iff_adjusted : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  exact ⟨fun h V G s v Y fs w => (disk w).mp (h V G s v Y fs w),
    fun h V G s v Y fs w => (disk w).mpr (h V G s v Y fs w)⟩

end Xinghan.Joint.MarkedFaces
