import FourteenMarkedFacesProjection

/-! 五点少数位直接给出面展开中的目标。平方升阶后可以去掉每份标价，只保留两点是否被核固定。 -/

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


def surplus (Y : Seat → V) (p : V → Bool) := level Y p * level Y p - 1

theorem disk_support (w : Completion.scene G s v Y fs) :
    inside (s.erase v) (fs.flatMap sides) :=
  AdjacencySum.contains (cut_support w.supp) (FaceExpansion.edge_table w)

theorem criterion (w : Completion.scene G s v Y fs) :
    DoubleUse G v ↔ 0 < mass (s.erase v) fs (minority Y) := by
  have a := disk_support w
  have nd := w.supp.1.erase v
  have h (p : V → Bool) : 0 ≤ minority Y p * block fs p :=
    Int.mul_nonneg (marked _) (nonnegative a nd p)
  have r (p : V → Bool) : 0 < minority Y p * block fs p ↔
      (level Y p = 3 ∨ level Y p = -3) ∧ ¬ Cancellation.bad (fs.flatMap sides) p := by
    rw [← good a nd p]
    by_cases k : level Y p = 3 ∨ level Y p = -3 <;> simp only [minority,mark,k] <;> simp
  rw [FiveMoment.four_to_one w (FaceExpansion.edge_table w),expand,
    SignedSum.positive (fun p _ => h p)]
  simp only [r]

theorem recover (w : Completion.scene G s v Y fs) :
    mass (s.erase v) fs (surplus Y) = 8 * mass (s.erase v) fs (minority Y) := by
  have a := disk_support w
  have nd := w.supp.1.erase v
  rw [expand,expand,← SignedSum.factor]
  apply SignedSum.change
  intro p _
  by_cases k : 0 < block fs p
  · obtain ⟨q,l⟩ := (Cancellation.criterion a nd p).mpr ((good a nd p).mp k)
    have r := FiveMoment.square w.wheel ((AdjacencySum.proper_iff (FaceExpansion.edge_table w)).mp l)
    rw [surplus,r]
    grind only
  · have n := nonnegative a nd p
    simp [show block fs p = 0 by omega]

noncomputable def edgeSum (s : List V) (ts : List (Face V)) (x y : V) :=
  mark (TriangleRatio.fixedEdge s (ts.flatMap sides) x y)

noncomputable def fixedPairs (s : List V) (ts : List (Face V)) (Y : Seat → V) :=
  five (fun i => edgeSum s ts (Y i) (Y (next i))) +
  five (fun i => edgeSum s ts (Y i) (Y (next (next i))))

theorem edge_read (nd : s.Nodup) (ts : List (Face V)) (x y : V) :
    localWeight s ts (PairReading.read x y) = weight s ts * edgeSum s ts x y :=
  TriangleRatio.one_edge nd _ _ _

end Xinghan.Joint.MarkedFaces
