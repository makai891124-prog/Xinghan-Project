import FourteenFirstMassBill

/-! 每条边界边只在一个面上出现。于是按面累加恒同对，恰得五个位置，不需区分面表的构型。 -/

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

theorem one (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) (o : Seat) :
    hit (sides f₁) Y o = ((sides f₁).count (Y o,Y (next o)) : Int) := by
  have a := CutPath.actual w o
  have b : (Y (next o),Y o) ∉ sides f₁ := fun h => a.2 (List.mem_flatMap.mpr ⟨_,u,h⟩)
  have r : (sides f₁).Nodup := by
    have j := (SmallControl.sides_once w.wheel w.shortest).sublist
      (BoundaryParity.side_sub (List.singleton_sublist.mpr u))
    simpa using j
  have k : Y o ≠ Y (next o) := fun h => (cut G v).irr _ (h ▸ w.wheel.edge o)
  rw [hit,OneTriangle.link_iff (w.supp.1.erase v) (LayerBudget.scene w _ u) k,r.count]
  simp [mark,link,b]
  split <;> rfl

theorem flatten (fs : List (Face V)) (x y : V) :
    acc fs (fun f => ((sides f).count (x,y) : Int)) =
      ((fs.flatMap sides).count (x,y) : Int) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.flatMap_cons,List.count_append,Int.natCast_add,acc,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

theorem reading (w : Completion.scene G s v Y fs) (o : Seat) :
    acc fs (fun f => hit (sides f) Y o) = 1 := by
  rw [SignedSum.change (g := fun f => ((sides f).count (Y o,Y (next o)) : Int))
      (fun _ u => one w u o),flatten,(SmallControl.sides_once w.wheel w.shortest).count,
    ite_eq_left (show (Y o,Y (next o)) ∈ fs.flatMap sides from (CutPath.actual w o).1)]
  rfl

theorem sum (w : Completion.scene G s v Y fs) : acc fs (hits Y) = 5 := by
  have t (i) := reading w i
  change acc fs (fun f => five (hit (sides f) Y)) = _
  simp only [five,acc,sum_add] at t ⊢
  rw [t .p,t .q,t .r,t .s,t .t]
  rfl

end Xinghan.Joint.FirstMass
