import FourteenRimSpaceResult

/-! 切换一面时核重相等或相差四倍。模三略去这项差别，所有核重都与空选时同余。 -/

namespace Xinghan.Joint.RimParity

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

open BoundaryMass (gain)
open RimRank (degrees)
open Probes (silent)
variable {L : List (Edge V)} {a₀ b₀ d₀ n₀ : Nat} {ϑ : V → Bool}

open LayerBudget (valid real)

theorem one_face (nd : s.Nodup) (h : real s (f₁::ts)) :
    weight s (f₁::ts) % 3 = weight s ts % 3 := by
  obtain ⟨x,y,z⟩ := f₁
  have u : real s ts := fun f m => h f (List.mem_cons_of_mem _ m)
  have l := h _ List.mem_cons_self
  have t := BoundaryParity.remove [] ts x y z
  have a := TriangleRatio.ratio_cases nd (FixedFace.inside_all h) (FixedFace.inside_all u)
    t l.1 l.2.1 l.2.2.1
  unfold weight
  rcases a with ⟨_,_,i⟩|⟨_,_,i⟩|⟨_,_,i⟩ <;> omega

theorem congruent (nd : s.Nodup) (h : real s ts) :
    weight s ts % 3 = ((2 : Int) ^ s.length) % 3 := by
  induction ts with
  | nil =>
    have e : weight s [] = 2 ^ s.length := by
      have m (p : V → Bool) : mark (kernel [] p) = 1 := by simp [mark,RimSpace.zero_kernel]
      simp only [weight,size,List.flatMap_nil,m]
      exact Alternating.constant _ nd
    rw [e]
  | cons f ts ih =>
    rw [one_face nd h,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]

theorem parity (n : Nat) :
    ((2 : Int) ^ n) % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ]
    split at ih <;> split <;> omega

end Xinghan.Joint.RimParity
