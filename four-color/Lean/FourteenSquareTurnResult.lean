import FourteenSquareTurnChoice

/-! 只假设面和边界相抵。五份分别取隔位两点的报告，不可能把 0、2、4、1、3、0 这五对都补成合法着色。 -/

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

theorem start (a : trace Y p = beyond .p) (b : trace Y q = beyond .q)
    (d : trace Y t = beyond .s) : trace Y (combine p q t) = beside .p := by
  funext i
  change ((trace Y p i ^^ trace Y q i) ^^ trace Y t i) = _
  rw [a,b,d]
  cases i <;> rfl

theorem next_pair (b : trace Y q = beyond .q) (c : trace Y r = beyond .r)
    (e : trace Y t₀ = beyond .t) : trace Y (combine q r t₀) = beside .q := by
  funext i
  change ((trace Y q i ^^ trace Y r i) ^^ trace Y t₀ i) = _
  rw [b,c,e]
  cases i <;> rfl

theorem five_open (g : Surface G.edge Y fs)
    (a : trace Y p = beyond .p) (b : trace Y q = beyond .q)
    (c : trace Y r = beyond .r) (d : trace Y t = beyond .s) (e : trace Y t₀ = beyond .t)
    (pr : compatible G p r) (re : compatible G r t₀) (qe : compatible G q t₀)
    (qt : compatible G q t) : ¬ compatible G p t := by
  intro pt
  obtain ⟨x,y,z,h,k⟩ := turn g (start a b d) (next_pair b c e)
  exact k (one_line (localize pr h) (localize pt h) (localize qt h) (localize qe h) (localize re h))

theorem five (g : Surface G.edge Y fs) (a : ∀ i, trace Y (φ₁ i) = beyond i) :
    ¬ (∀ i, compatible G (φ₁ i) (φ₁ (next (next i)))) := by
  intro e
  exact five_open g (a .p) (a .q) (a .r) (a .s) (a .t)
    (e .p) (e .r) (fun x y h => (e .t x y h).symm) (e .q) (fun x y h => (e .s x y h).symm)

end Xinghan.Joint.SquareTurn
