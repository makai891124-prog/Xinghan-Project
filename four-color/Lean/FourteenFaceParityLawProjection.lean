import FourteenLayerBudgetResult

/-! 沿一批面的全部边同时比较核。每一种非零的差异记录在整张被选面表中也出现偶数次。 -/

namespace Xinghan.Joint.FaceParityLaw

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

open TriangleRatio (fixedEdge)


theorem projection (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    total (ts.flatMap sides) (fun x y => mark (tied (ts.flatMap sides) x y)) % 2 =
      (ts.length : Int) % 2 := by
  let l := s.erase v
  let E := AdjacencySum.edges (cut G v) l
  let D := ts.flatMap sides
  let B := BoundaryParity.keep E D
  have h : Supports (cut G v) l := cut_support w.supp
  have j : presents (cut G v) E := AdjacencySum.present h
  have d : simple E := AdjacencySum.once h.1 _
  have k : D.Nodup := (SmallControl.sides_once w.wheel w.shortest).sublist (BoundaryParity.side_sub u)
  have r : D ⊆ CornerSum.both E :=
    fun _ i => CornerSum.extends_edges w j ((BoundaryParity.side_sub u).subset i)
  have c : closed B := (BoundaryParity.conserved d k r ones).mp (BoundaryParity.each ts)
  have e (x y : V) : tied D x y ↔ tied B x y := by
    have b : ∀ p, kernel D p ↔ kernel B p := fun _ => BoundaryParity.conserved d k r _
    simp only [tied,b]
  have g (x y : V) : mark (tied D x y) = mark (tied D y x) := by
    have z : tied D x y ↔ tied D y x :=
      ⟨fun n p a => (n p a).symm,fun n p a => (n p a).symm⟩
    rw [z]
  have q := BoundaryParity.parity d k r (W := fun x y => mark (tied D x y)) g
  simp only [e] at q
  have m := BoundaryParity.parity d k r (W := fun _ _ => 1) (fun _ _ => rfl)
  rw [repeat_one,repeat_one] at m
  have z : D.length = 3 * ts.length := BinaryRows.triple ts
  have n := KernelThreads.parity w j d (BoundaryParity.sub E D) c
  change total D (fun x y => mark (tied D x y)) % 2 = _
  simp only [e]
  exact q.trans (n.trans (m.symm.trans (by omega)))

end Xinghan.Joint.FaceParityLaw
