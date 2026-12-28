import FourteenTetherAreaNet

/-! 只留下两坐标都各自同号通到外圈的回文面，正向与负向的数目之差仍然是二。 -/

namespace Xinghan.Joint.TetherArea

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

open SquareTurn (clean compatible combine line readOne apart)
variable {F₂ : V → V → V → Int} {F₃ : V → V → V → Prop}

open MirrorFace (chain mirror score)
variable {J K' : V → Int} {Q R' : V → Prop}

def anchored (G : Graph V) (Y : Seat → V) (p r t₀ q t : V → Bool) (x y z : V) :=
  mirror p r t₀ q t x y z ∧ hold G Y (combine p q t) (combine q r t₀) x y z

theorem along (g : sheet G v Y fs) (h : chain (cut G v) Y p r t₀ q t) :
    Area.add_faces fs (kept (cut G v) Y (combine p q t) (combine q r t₀)) = 2 := by
  rw [conserved g]
  exact SquareTurn.rim (SquareTurn.start h.a h.d h.e) (SquareTurn.next_pair h.d h.b h.c)

theorem anchored_count (g : sheet G v Y fs) (h : chain (cut G v) Y p r t₀ q t) :
    MirrorFace.mass fs (anchored (cut G v) Y p r t₀ q t) =
    2 + 2 * MirrorFace.down fs (kept (cut G v) Y (combine p q t) (combine q r t₀)) := by
  rw [MirrorFace.convert fs _ (kept (cut G v) Y (combine p q t) (combine q r t₀)) ?_,along g h]
  intro x y z i
  have e : tri (cut G v) x y z := g.shortest.1.1 _ i
  have m := MirrorFace.rule (SquareTurn.localize h.ab e) (SquareTurn.localize h.bc e)
    (SquareTurn.localize h.dc e) (SquareTurn.localize h.de e)
  by_cases a : hold (cut G v) Y (combine p q t) (combine q r t₀) x y z
  · simpa only [anchored,kept,a,and_true,ite_true,score] using m
  simp [anchored,kept,a]

theorem two (g : sheet G v Y fs) (h : chain (cut G v) Y p r t₀ q t) :
    2 ≤ MirrorFace.mass fs (anchored (cut G v) Y p r t₀ q t) := by
  rw [anchored_count g h]
  have a (F : V → V → V → Int) : 0 ≤ MirrorFace.down fs F :=
    nn (xs := fs) (f := fun f => mark (F f.1 f.2.1 f.2.2 = -1)) fun _ _ => marked _
  have d := a (kept (cut G v) Y (combine p q t) (combine q r t₀))
  omega

end Xinghan.Joint.TetherArea
