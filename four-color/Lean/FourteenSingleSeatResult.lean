import FourteenSingleSeatSplit

/-! 直接读四比一的局部权等于单独成簇的位置数乘上五处恒同的局部权。 -/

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

noncomputable def singles (D : List (Edge V)) (Y : Seat → V) :=
  five (fun i => mark (single D Y i))

theorem exact (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    localWeight (s.erase v) ts (minority Y) =
      singles (ts.flatMap sides) Y * constantWeight (s.erase v) ts Y := by
  rw [reads]
  simp only [singles,five,unit (w.supp.1.erase v) (OuterKernel.faces w u),Int.add_mul]

theorem exists_iff (D : List (Edge V)) (Y : Seat → V) :
    0 < singles D Y ↔ ∃ i, single D Y i := by
  simp only [singles,five]
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have a (i : Seat) : ¬single D Y i := fun f => n ⟨i,f⟩
    simp [mark,a] at h
  rintro ⟨i,r⟩
  have a := marked (single D Y .p)
  have b := marked (single D Y .q)
  have c := marked (single D Y .r)
  have d := marked (single D Y .s)
  have e := marked (single D Y .t)
  have h : mark (single D Y i) = 1 := by simp [mark,r]
  cases i <;> omega

theorem disk (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    0 < localWeight (s.erase v) ts (minority Y) ↔
      ∃ i, ∀ j, tied (ts.flatMap sides) (Y i) (Y j) → j = i := by
  rw [exact w u]
  change _ ↔ ∃ i, single (ts.flatMap sides) Y i
  rw [← exists_iff]
  have a := positive (s.erase v) ts Y
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    exact (Int.not_lt.mpr (Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp k) (Int.le_of_lt a))) h
  exact fun h => Int.mul_pos h a

end Xinghan.Joint.SingleSeat
