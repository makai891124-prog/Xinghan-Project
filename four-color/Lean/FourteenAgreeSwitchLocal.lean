import FourteenAngleFilterResult

/-! 在所有真实三角形上都要求两种读数。包含围住其他顶点的三角形，因而不依赖选择哪一张面表。 -/

namespace Xinghan.Joint.AgreeSwitch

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

open MixedFaces (mixed varies retained amount)
variable {C : Weave Λ V fs D}

open Xinghan.Fixed (Wheel Good)
open Chambers (tri)
variable {i₁' i₂' i₃' : Seat}
variable {P₁ : V → Prop} {ε : Bool} {α₁ β₁ : V → Color}

def admissible (G : Graph V) (p : V → Bool) :=
  ∀ x y z, tri G x y z → (p x ≠ p y ∨ p y ≠ p z)

def part (p q : V → Bool) (ε : Bool) (x : V) := (p x ^^ q x) = ε

def region (G : Graph V) (p q : V → Bool) (ε : Bool) (x y : V) :=
  Walk G.edge (part p q ε) x y

noncomputable def flipAt (P : V → Prop) (p : V → Bool) (x : V) :=
  if P x then !p x else p x

theorem region_same (G : Graph V) (p q : V → Bool) (ε : Bool) (x : V) :
    region G p q ε x = region G q p ε x := by
  have t : part p q ε = part q p ε := by funext y; simp [part,Bool.xor_comm]
  funext y
  unfold region
  rw [t]

theorem both (h : part p q ε x) : region G p q ε x x := .start h

theorem outside (h : ¬part p q ε y) : ¬region G p q ε x y := fun r => h r.ends

theorem extend (h : region G p q ε x y) (e : G.edge y z) (k : part p q ε z) :
    region G p q ε x z := Walk.step h (.inl e) k

theorem relation {a b c : Bool} (h : (a ^^ b) = c) : (!a) = (b ^^ (!c)) := by
  subst c
  cases a <;> cases b <;> rfl

theorem different {a b c : Bool} (h : (a ^^ b) ≠ c) : a = (b ^^ (!c)) := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem copy (h : region G p q ε x y) (e : y = z ∨ G.edge y z) :
    flipAt (region G p q ε x) p z = (q z ^^ (!ε)) := by
  unfold flipAt
  split
  · rename_i k
    exact relation k.ends
  rename_i k
  apply different
  change ¬part p q ε z
  intro t
  rcases e with rfl|e
  · exact k h
  exact k (extend h e t)

end Xinghan.Joint.AgreeSwitch
