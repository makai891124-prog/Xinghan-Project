import FourteenSquareTurnArea

/-! 三角形上若三份读数两两不共用同号边，则每条边恰有一份给出同号，三份异或恒定。 -/

namespace Xinghan.Joint.SquareTurn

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

open AgreeSwitch (admissible part region flipAt)
variable {I₁ : Seat → V}

open WeakBoundary (pairAt)
open Xinghan.Fixed (cube_nodup)
variable {ω : (V → Bool) × (V → Bool)} {R₀ : V → Bool}
  {α₂ β₂ : Bool}

open TwinField (patch total bucket turn accepts)
variable {p₁ q₁ : Seat → Bool}

open TwinNumbers (beside beyond)
open StripFlow (sheet)
variable {φ₁ φ₂ : Seat → V → Bool}
  {b₁' b₂' b₃' b₄' b₅' : Bool}

def apart (p q : V → Bool) (x y : V) := p x ≠ p y ∨ q x ≠ q y

def clean (p q : V → Bool) (x y z : V) :=
  apart p q x y ∧ apart p q y z ∧ apart p q z x

def compatible (G : Graph V) (p q : V → Bool) :=
  ∀ x y, G.edge x y → apart p q x y

def combine (p q r : V → Bool) (x : V) := p x ^^ q x ^^ r x

theorem symm (h : clean p q x y z) : clean q p x y z :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem rotate (h : clean p q x y z) : clean p q y z x := ⟨h.2.1,h.2.2,h.1⟩

theorem localize (a : compatible G p q) (e : tri G x y z) : clean p q x y z :=
  ⟨a _ _ e.1,a _ _ e.2.1,a _ _ e.2.2⟩

theorem shared (a : clean p q x y z) (b : clean p r x y z)
    (c : clean q r x y z) : p x = p y ∨ q x = q y ∨ r x = r y := by
  by_cases u : p x = p y
  · exact .inl u
  right
  by_cases k : p y = p z
  · have m := a.2.1.resolve_left (not_not.mpr k)
    have n := b.2.1.resolve_left (not_not.mpr k)
    rcases c.2.2 with i|i
    · exact .inl (Gauge.bit_unique i (Ne.symm m))
    exact .inr (Gauge.bit_unique i (Ne.symm n))
  have h : p z = p x := Gauge.bit_unique k (Ne.symm u)
  have m := a.2.2.resolve_left (not_not.mpr h)
  have n := b.2.2.resolve_left (not_not.mpr h)
  rcases c.2.1 with i|i
  · exact .inl (Gauge.bit_unique m (Ne.symm i))
  exact .inr (Gauge.bit_unique n (Ne.symm i))

end Xinghan.Joint.SquareTurn
