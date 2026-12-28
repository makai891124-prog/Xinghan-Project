import FourteenOuterKernelResult

/-! 边界上一席能独取一位，当且仅当它在全核的等价关系中单独成簇。 -/

namespace Xinghan.Joint.SingleSeat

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

def single (D : List (Edge V)) (Y : Seat → V) (o : Seat) :=
  ∀ j, tied D (Y o) (Y j) → j = o

def atOne (o i : Seat) := decide (i = o)

def plain (ρ : Seat → Bool) := ∀ j, ρ j = ρ .p

def alone (o : Seat) (ρ : Seat → Bool) :=
  ∀ j, (ρ j = ρ o ↔ j = o)

theorem allowed : compatible D Y (atOne o) ↔ single D Y o := by
  constructor
  · intro h j t
    simpa [atOne] using (h o j t).symm
  intro h i j t
  by_cases e : i = o
  · subst i
    rw [h j t]
  have u : j ≠ o := by
    rintro rfl
    exact e (h i fun p m => (t p m).symm)
  simp [atOne,e,u]

theorem available (f : full s D Y) :
    single D Y o ↔ realized s D Y (atOne o) := by rw [← f,allowed]

theorem necessary (k : kernel D p) (a : alone o (trace Y p)) : single D Y o :=
  fun j t => (a j).mp (t p k).symm

theorem constant_at (o : Seat) : plain ρ ↔ ∀ i, ρ i = ρ o :=
  ⟨fun h i => (h i).trans (h o).symm,fun h i => (h i).trans (h .p).symm⟩

theorem change (o : Seat) : alone o (fun i => ρ i ^^ atOne o i) ↔ plain ρ := by
  rw [constant_at o]
  unfold alone
  apply forall_congr'
  intro i
  by_cases e : i = o
  · subst i
    simp
  simp only [atOne,decide_eq_false e,Bool.xor_false]
  cases ρ i <;> cases ρ o <;> simp [e]

end Xinghan.Joint.SingleSeat
