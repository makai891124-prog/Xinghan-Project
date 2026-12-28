import FourteenMixedFacesPair

/-! 一次性保留每张面都有两种读数的报告。筛选只依赖原报告和全图，与如何选面无关。 -/

namespace Xinghan.Joint.MixedFaces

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

theorem annihilate (nd : s.Nodup) (a : inside s (fs.flatMap sides))
    (t : ¬ mixed fs p) : block fs p = 0 := by
  obtain ⟨f,k,r⟩ : ∃ f ∈ fs, ¬varies p f := Classical.byContradiction fun j =>
    t fun f m => Classical.byContradiction fun b => j ⟨f,m,b⟩
  obtain ⟨us,vs,e⟩ := List.append_of_mem k
  change acc (parts fs) (piece p) = 0
  rw [e,FixedFace.pair_sum]
  apply SignedSum.zero
  intro ts m
  apply SignedSum.zero
  intro ts₀ n
  exact cancel nd a e r (SignedSum.selected.mp m) (SignedSum.selected.mp n)

theorem simultaneous (nd : s.Nodup) (a : inside s (fs.flatMap sides)) (F : (V → Bool) → Int) :
    mass s fs F = mass s fs (fun p => F p * mark (mixed fs p)) := by
  rw [MarkedFaces.expand,MarkedFaces.expand]
  apply SignedSum.change
  intro p _
  by_cases t : mixed fs p
  · simp [mark,t]
  simp [annihilate nd a t]

def retained (fs : List (Face V)) (Y : Seat → V) (p : V → Bool) :=
  (level Y p = 3 ∨ level Y p = -3) ∧ mixed fs p

noncomputable def amount (l : List V) (fs ts : List (Face V)) (Y : Seat → V) :=
  acc (switchCube l) (fun p => mark (kernel (ts.flatMap sides) p ∧ retained fs Y p))

theorem read (l : List V) (fs ts : List (Face V)) (Y : Seat → V) :
    localWeight l ts (fun p => minority Y p * mark (mixed fs p)) = amount l fs ts Y := by
  apply SignedSum.change
  intro p _
  simp only [minority,retained,mark]
  split <;> split <;> split <;> simp_all

theorem kept (w : Completion.scene G s v Y fs) :
    mass (s.erase v) fs (minority Y) =
      acc (parts fs) (fun ts => (-1 : Int) ^ ts.length * amount (s.erase v) fs ts Y) := by
  rw [simultaneous (w.supp.1.erase v) (MarkedFaces.disk_support w)]
  simp only [mass,read]

end Xinghan.Joint.MixedFaces
