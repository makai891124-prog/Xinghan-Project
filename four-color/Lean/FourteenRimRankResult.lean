import FourteenRimRankCount

/-! 五处的全同权和整个核的比值完全由边界簇数确定。每增加一簇，纤维数翻一倍。 -/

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

theorem size_count (nd : s.Nodup) (f : full s D Y) (is : List Seat) :
    size s D = 2 ^ rank D Y is * count s D Y is := by
  induction is with
  | nil =>
    have h (p : V → Bool) : held Y [] p := by simp [held]
    simp only [rank,count,Int.pow_zero,Int.one_mul,size]
    apply SignedSum.change
    intro p _
    simp [term,h]
  | cons i is ih =>
    rw [ih,rank]
    by_cases t : seen D Y is i
    · rw [ite_eq_left t,same t]
    rw [ite_eq_right t,double nd f t,Int.pow_succ,Int.mul_assoc]

def rest : List Seat := [.q,.r,.s,.t]

noncomputable def degrees (D : List (Edge V)) (Y : Seat → V) := rank D Y rest

theorem condition (Y : Seat → V) (p : V → Bool) :
    held Y rest p ↔ plain (trace Y p) := by
  constructor
  · intro h i
    cases i
    · rfl
    all_goals exact h _ (by simp [rest])
  exact fun h i _ => h i

theorem all (l : List V) (ts : List (Face V)) (Y : Seat → V) :
    count l (ts.flatMap sides) Y rest = constantWeight l ts Y := by
  apply SignedSum.change
  intro p _
  simp only [term,condition,mark]
  split <;> split <;> split <;> simp_all

theorem exact (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    weight (s.erase v) ts =
      2 ^ degrees (ts.flatMap sides) Y * constantWeight (s.erase v) ts Y := by
  rw [← all]
  exact size_count (w.supp.1.erase _) (OuterKernel.faces w u) _

theorem bound (D : List (Edge V)) (Y : Seat → V) (is : List Seat) : rank D Y is ≤ is.length := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih => rw [rank,List.length_cons]; split <;> omega

theorem upper (D : List (Edge V)) (Y : Seat → V) : degrees D Y ≤ 4 := bound D Y rest

theorem ratio (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    2 ^ degrees (ts.flatMap sides) Y * localWeight (s.erase v) ts (minority Y) =
    singles (ts.flatMap sides) Y * weight (s.erase v) ts := by
  rw [exact w u,SingleSeat.exact w u]
  ac_rfl

end Xinghan.Joint.RimRank
