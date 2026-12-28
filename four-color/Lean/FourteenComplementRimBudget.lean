import FourteenComplementRimLock

/-! 互补两侧的独立位置错一格后不能重合。若两侧各有一处，合计严格少于五。 -/

namespace Xinghan.Joint.ComplementRim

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

noncomputable def signal (D : List (Edge V)) (Y : Seat → V) (o : Seat) :=
  mark (single D Y o)

theorem bound (w : Completion.scene G s v Y fs) (d : divide fs ts us) (o : Seat) :
    signal (ts.flatMap sides) Y o + signal (us.flatMap sides) Y (next o) ≤ 1 := by
  by_cases t : single (ts.flatMap sides) Y o
  · simp [signal,mark,t,forbidden w d t]
  simp only [signal,mark,t,ite_false]
  split <;> omega

theorem five_bound (a b : Seat → Int) (k : ∀ i, a i + b (next i) ≤ 1) :
    five a + five b ≤ 5 ∧
    (five a + five b = 5 → ∀ i, a i + b (next i) = 1) := by
  have e := k .p
  have f := k .q
  have g := k .r
  have h := k .s
  have l := k .t
  simp only [next] at e f g h l
  unfold five
  refine ⟨by omega,?_⟩
  intro m i
  cases i <;> simp only [next] <;> omega

theorem at_most (w : Completion.scene G s v Y fs) (d : divide fs ts us) :
    singles (ts.flatMap sides) Y + singles (us.flatMap sides) Y ≤ 5 :=
  (five_bound _ _ (bound w d)).1

theorem equality (w : Completion.scene G s v Y fs) (d : divide fs ts us)
    (t : singles (ts.flatMap sides) Y + singles (us.flatMap sides) Y = 5) :
    ∀ i, signal (ts.flatMap sides) Y i = signal (ts.flatMap sides) Y .p := by
  have a := (five_bound _ _ (bound w d)).2 t
  have b := (five_bound _ _ (bound w (BoundaryMass.symm d))).2 (by rw [Int.add_comm]; exact t)
  have r (o : Seat) : signal (ts.flatMap sides) Y o =
      signal (ts.flatMap sides) Y (next (next o)) := by
    have := a o
    have := b (next o)
    omega
  have e := r .p
  have f := r .r
  have g := r .t
  have h := r .q
  simp only [next] at e f g h
  intro i
  cases i <;> omega

theorem both (w : Completion.scene G s v Y fs) (d : divide fs ts us)
    (a : 0 < singles (ts.flatMap sides) Y) (b : 0 < singles (us.flatMap sides) Y) :
    singles (ts.flatMap sides) Y + singles (us.flatMap sides) Y ≤ 4 := by
  have z := at_most w d
  apply Classical.byContradiction
  intro t
  have k := equality w d (by omega)
  have l : singles (ts.flatMap sides) Y = 5 * signal (ts.flatMap sides) Y .p := by
    change five (signal (ts.flatMap sides) Y) = _
    simp only [five,k]
    omega
  omega

end Xinghan.Joint.ComplementRim
