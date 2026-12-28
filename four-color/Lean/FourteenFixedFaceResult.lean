import FourteenFixedFaceSum

/-! 任意固定一面，精确消去它的等重配对。每一份保留项所用的筛，取决于它自己的整张核。 -/

namespace Xinghan.Joint.FixedFace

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

open LayerBudget (valid real)
open FaceParityLaw (openFace)
variable {us vs : List (Face V)}


noncomputable def kept (s : List V) (f : Face V) (ts : List (Face V)) :=
  mark (openFace s (ts.flatMap sides) f) * signed s ts

noncomputable def pruned (s : List V) (fs : List (Face V)) (f : Face V) :=
  acc (parts fs) (kept s f)

theorem local_value (nd : s.Nodup) (h : real s (us ++ f₁::vs)) (i : fs.Sublist us)
    (j : ts.Sublist vs) :
    4 * (signed s (fs++ts) + signed s (fs++f₁::ts)) =
      3 * (kept s f₁ (fs++ts) + kept s f₁ (fs++f₁::ts)) := by
  obtain ⟨x,y,z⟩ := f₁
  obtain ⟨r,t,l⟩ := local_real h i j
  have k := TriangleRatio.reduction nd (inside_all r) (inside_all t)
    (BoundaryParity.remove fs ts x y z).back l.1 l.2.1 l.2.2.1
  have e : (fs++(x,y,z)::ts).length = (fs++ts).length + 1 := by simp [Nat.add_assoc]
  simp only [kept,signed,weight,openFace,e,Int.pow_succ]
  have g := congrArg (fun b => (-1 : Int) ^ (fs++ts).length * b) k
  grind only

theorem four_three (nd : s.Nodup) (h : real s fs) (t : f₁ ∈ fs) :
    4 * partition s fs = 3 * pruned s fs f₁ := by
  obtain ⟨us,vs,rfl⟩ := List.append_of_mem t
  rw [partition,pruned,pair_sum,pair_sum,← SignedSum.factor,← SignedSum.factor]
  apply SignedSum.change
  intro i m
  rw [← SignedSum.factor,← SignedSum.factor]
  apply SignedSum.change
  intro j n
  exact local_value nd h (SignedSum.selected.mp m) (SignedSum.selected.mp n)

end Xinghan.Joint.FixedFace
