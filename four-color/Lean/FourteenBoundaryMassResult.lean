import FourteenBoundaryMassPairs

/-! 每一对面表只保留偶数在前的方向。严格性只取决于两侧能单独变化的位置数之差，用它们共同的内部实现数计重。 -/

namespace Xinghan.Joint.BoundaryMass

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

noncomputable def gain (l : List V) (Y : Seat → V) (ts us : List (Face V)) :=
  if ts.length % 2 = 0 then
    (singles (ts.flatMap sides) Y - singles (us.flatMap sides) Y) * constantWeight l ts Y
  else 0

noncomputable def surplusSum (l : List V) (fs : List (Face V)) (Y : Seat → V) :=
  acc (bothParts fs) (fun k => gain l Y k.1 k.2)

noncomputable def plus (l : List V) (Y : Seat → V) (ts : List (Face V)) :=
  if ts.length % 2 = 0 then localWeight l ts (minority Y) else 0

noncomputable def minus (l : List V) (Y : Seat → V) (ts : List (Face V)) :=
  if ts.length % 2 = 0 then 0 else -localWeight l ts (minority Y)

theorem pair (w : Completion.scene G s v Y fs) (h : divide fs ts us) :
    gain (s.erase v) Y ts us = plus (s.erase v) Y ts + minus (s.erase v) Y us := by
  have a := TopLayer.odd w
  have k := length h
  unfold gain plus minus
  rw [SingleSeat.exact w (left_sub h),SingleSeat.exact w (left_sub (symm h)),preserved w h]
  by_cases t : ts.length % 2 = 0
  · have b : us.length % 2 ≠ 0 := by omega
    rw [ite_eq_left t,ite_eq_left t,ite_eq_right b,Int.sub_mul,Int.sub_eq_add_neg]
  have b : us.length % 2 = 0 := by omega
  rw [ite_eq_right t,ite_eq_right t,ite_eq_left b,Int.zero_add]

theorem account (l : List V) (Y : Seat → V) (ts : List (Face V)) :
    plus l Y ts + minus l Y ts = (-1 : Int) ^ ts.length * localWeight l ts (minority Y) := by
  unfold plus minus
  rw [← SignedSum.sign,phase]
  split <;> split <;> first | omega | simp

theorem exact (w : Completion.scene G s v Y fs) :
    surplusSum (s.erase v) fs Y = mass (s.erase v) fs (minority Y) := by
  let l := s.erase v
  have h : surplusSum l fs Y =
      acc (bothParts fs) (fun k => plus l Y k.1 + minus l Y k.2) :=
    SignedSum.change fun _ u => pair w (actual u)
  rw [h,acc,sum_add]
  change acc (bothParts fs) (fun k => plus l Y k.1) +
    acc (bothParts fs) (fun k => minus l Y k.2) = _
  rw [first fs (plus l Y),second fs (minus l Y),acc,acc,← sum_add]
  exact SignedSum.change fun t _ => account l Y t

theorem disk (w : Completion.scene G s v Y fs) :
    DoubleUse G v ↔ 0 < surplusSum (s.erase v) fs Y := by rw [exact w,MarkedFaces.criterion w]

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs → 0 < surplusSum (s.erase v) fs Y

theorem four_iff : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  exact ⟨fun h V G s v Y fs w => (disk w).mp (h V G s v Y fs w),
    fun h V G s v Y fs w => (disk w).mpr (h V G s v Y fs w)⟩

end Xinghan.Joint.BoundaryMass
