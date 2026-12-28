import FourteenComplementRimBudget

/-! 以一处为参考，对其余位置逐一问是否引入新的等价类。新类可整体翻动，其余已读位置保持。 -/

namespace Xinghan.Joint.RimRank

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

def seen (D : List (Edge V)) (Y : Seat → V) (is : List Seat) (i : Seat) :=
  ∃ j ∈ (Seat.p :: is), tied D (Y i) (Y j)

noncomputable def rank (D : List (Edge V)) (Y : Seat → V) : List Seat → Nat
  | [] => 0
  | i :: l => if seen D Y l i then rank D Y l else rank D Y l + 1

def held (Y : Seat → V) (is : List Seat) (p : V → Bool) :=
  ∀ i ∈ is, p (Y i) = p (Y .p)

noncomputable def here (D : List (Edge V)) (Y : Seat → V) (o i : Seat) :=
  decide (tied D (Y o) (Y i))

theorem self (D : List (Edge V)) (Y : Seat → V) (o : Seat) : here D Y o o = true :=
  decide_eq_true (show tied D (Y o) (Y o) from fun _ _ => rfl)

theorem uniform (D : List (Edge V)) (Y : Seat → V) (o : Seat) :
    compatible D Y (here D Y o) := by
  intro i j h
  have a : tied D (Y o) (Y i) ↔ tied D (Y o) (Y j) :=
    ⟨fun k p m => (k p m).trans (h p m),fun k p m => (k p m).trans (h p m).symm⟩
  simp [here,a]

theorem fresh (f : full l D Y) (h : ¬ seen D Y is o) :
    ∃ p ∈ switchCube l, kernel D p ∧ p (Y o) = true ∧
      p (Y .p) = false ∧ held Y is p := by
  obtain ⟨p,m,a,k⟩ := (f _).mp (uniform D Y o)
  have r (i : Seat) (t : i ∈ Seat.p :: is) : p (Y i) = false := by
    have e : ¬ tied D (Y o) (Y i) := fun j => h ⟨i,t,j⟩
    exact (congrFun k i).trans (decide_eq_false e)
  have i := r _ List.mem_cons_self
  exact ⟨p,m,a,(congrFun k o).trans (self _ _ _),i,
    fun j b => (r j (List.mem_cons_of_mem _ b)).trans i.symm⟩

theorem reuse (a : kernel D p) (b : held Y is p) (c : seen D Y is o) :
    p (Y o) = p (Y .p) := by
  obtain ⟨i,r,h⟩ := c
  rcases List.mem_cons.mp r with rfl | r
  · exact h p a
  exact (h p a).trans (b i r)

end Xinghan.Joint.RimRank
