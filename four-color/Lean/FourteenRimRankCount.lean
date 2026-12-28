import FourteenRimRankFresh

/-! 按名单约束当前核的读数。加入旧簇时不损失实现，加入新簇时由同一核中的平移恰好平分。 -/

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

noncomputable def term (D : List (Edge V)) (Y : Seat → V) (is : List Seat) (p : V → Bool) :=
  mark (held Y is p ∧ kernel D p)

noncomputable def count (s : List V) (D : List (Edge V)) (Y : Seat → V) (is : List Seat) :=
  acc (switchCube s) (term D Y is)

theorem cons : held Y (o::is) p ↔ p (Y o) = p (Y .p) ∧ held Y is p := by
  simp only [held,List.forall_mem_cons]

theorem same (h : seen D Y is o) : count s D Y (o::is) = count s D Y is := by
  apply SignedSum.change
  intro p _
  have b : held Y (o::is) p ∧ kernel D p ↔ held Y is p ∧ kernel D p := by
    rw [cons]
    exact ⟨fun k => ⟨k.1.2,k.2⟩,fun k => ⟨⟨reuse k.2 k.1 h,k.1⟩,k.2⟩⟩
  simp only [term,b]

theorem toggle (a : held Y is p) (q : V → Bool) : held Y is (shift p q) ↔ held Y is q := by
  unfold held
  apply forall_congr'
  intro i
  apply forall_congr'
  intro k
  simp only [shift,a i k]
  cases p (Y .p) <;> simp

theorem halved (e : p (Y o) = true) (r : p (Y .p) = false) (k : kernel D p)
    (a : held Y is p) (q : V → Bool) :
    term D Y (o::is) q + term D Y (o::is) (shift p q) = term D Y is q := by
  have t : shift p q (Y o) = shift p q (Y .p) ↔ q (Y o) ≠ q (Y .p) := by
    simp only [shift,e,r]
    cases q (Y o) <;> cases q (Y .p) <;> simp
  simp only [term,cons,t,toggle a,Probes.shift_kernel k]
  by_cases u : q (Y o) = q (Y .p) <;> simp [u,mark]

theorem double (nd : s.Nodup) (f : full s D Y) (h : ¬seen D Y is o) :
    count s D Y is = 2 * count s D Y (o::is) := by
  obtain ⟨p,m,k,e,r,a⟩ := fresh f h
  have u := (translate nd m (term D Y (o::is)))
  have t : acc (switchCube s) (fun q =>
      term D Y (o::is) q + term D Y (o::is) (shift p q)) = count s D Y is :=
    SignedSum.change fun q _ => halved e r k a q
  rw [acc,sum_add] at t
  simp only [count,acc] at u t ⊢
  omega

end Xinghan.Joint.RimRank
