import FourteenPartialSumResult

/-! 先固定同一份第一位再对面求和。把边界要求带回原来的全部内部实现，重数不丢。 -/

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


noncomputable def block (fs : List (Face V)) (p : V → Bool) :=
  acc (parts fs) fun ts => (-1 : Int) ^ ts.length * mark (kernel (ts.flatMap sides) p)

theorem project (a : inside s (fs.flatMap sides)) (nd : s.Nodup) (p : V → Bool) :
    2 ^ fs.length * completions s (fs.flatMap sides) p = 2 ^ s.length * block fs p := by
  unfold completions block
  rw [← SignedSum.factor,← SignedSum.factor]
  simp only [← FaceExpansion.faces]
  rw [exchange]
  apply SignedSum.change
  intro ts m
  have r := FaceExpansion.subset (SignedSum.selected.mp m).subset
  have i : inside s (ts.flatMap sides) := fun x y e => a x y (r e)
  unfold FaceExpansion.summand
  rw [SignedSum.factor,Alternating.scalar i nd,Int.mul_left_comm]

theorem nonnegative (a : inside s (fs.flatMap sides)) (nd : s.Nodup) (p : V → Bool) :
    0 ≤ block fs p :=
  scale_nn (project a nd p) (Int.pow_pos (by decide)) (Int.pow_pos (by decide))
    (SignedSum.nn fun _ _ => marked _)

theorem exists_completion (a : inside s E) (p : V → Bool) :
    0 < completions s E p ↔ ∃ q, proper E p q := by
  rw [completions,SignedSum.positive fun _ _ => marked _]
  simp only [yes]
  constructor
  · rintro ⟨q,_,e⟩
    exact ⟨q,e⟩
  rintro ⟨q,e⟩
  obtain ⟨r,m,h⟩ := cube_matches s q
  refine ⟨r,m,?_⟩
  intro x y v
  obtain ⟨i,j⟩ := a x y v
  simp only [label,h x i,h y j]
  exact e x y v

theorem good (a : inside s (fs.flatMap sides)) (nd : s.Nodup) (p : V → Bool) :
    0 < block fs p ↔ ¬Cancellation.bad (fs.flatMap sides) p := by
  rw [scale_pos (project a nd p) (Int.pow_pos (by decide)) (Int.pow_pos (by decide)),
    exists_completion a,Cancellation.criterion a nd]

noncomputable def localWeight (s : List V) (ts : List (Face V)) (F : (V → Bool) → Int) :=
  acc (switchCube s) (fun p => F p * mark (kernel (ts.flatMap sides) p))

noncomputable def mass (s : List V) (fs : List (Face V)) (F : (V → Bool) → Int) :=
  acc (parts fs) (fun ts => (-1 : Int) ^ ts.length * localWeight s ts F)

theorem expand (s : List V) (fs : List (Face V)) (F : (V → Bool) → Int) :
    mass s fs F = acc (switchCube s) (fun p => F p * block fs p) := by
  have r (p : V → Bool) : F p * block fs p = acc (parts fs) (fun ts =>
      (-1 : Int) ^ ts.length * (F p * mark (kernel (ts.flatMap sides) p))) := by
    rw [block,← SignedSum.factor]
    apply SignedSum.change
    intro ts _
    ac_rfl
  simp only [r]
  rw [exchange]
  simp only [SignedSum.factor,mass,localWeight]

end Xinghan.Joint.MarkedFaces
