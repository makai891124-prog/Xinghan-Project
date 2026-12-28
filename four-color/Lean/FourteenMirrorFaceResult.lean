import FourteenMirrorFaceScore

/-! 五份报告只拼成四对，不预设首尾可以相接。所有正向回文面比负向回文面恰好多两处。 -/

namespace Xinghan.Joint.MirrorFace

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

structure chain (G : Graph V) (Y : Seat → V) (p r t₀ q t : V → Bool) : Prop where
  a : trace Y p = beyond .p
  b : trace Y r = beyond .r
  c : trace Y t₀ = beyond .t
  d : trace Y q = beyond .q
  e : trace Y t = beyond .s
  ab : compatible G p r
  bc : compatible G r t₀
  dc : compatible G q t₀
  de : compatible G q t

noncomputable def mass (fs : List (Face V)) (P : V → V → V → Prop) :=
  Area.add_faces fs (fun x y z => mark (P x y z))

noncomputable def down (fs : List (Face V)) (F : V → V → V → Int) :=
  mass fs (fun x y z => F x y z = -1)

theorem net (g : Surface G.edge Y fs) (h : chain G Y p r t₀ q t) :
    Area.add_faces fs (score p r t₀ q t) = 2 := by
  rw [score,← Area.sum,Surgery.side_sum g (Area.wedge_skew _ _)]
  exact SquareTurn.rim (SquareTurn.start h.a h.d h.e) (SquareTurn.next_pair h.d h.b h.c)

theorem convert (fs : List (Face V)) (P : V → V → V → Prop) (F : V → V → V → Int)
    (a : ∀ x y z, (x,y,z) ∈ fs →
      (P x y z ∧ (F x y z = 1 ∨ F x y z = -1)) ∨ (¬ P x y z ∧ F x y z = 0)) :
    mass fs P = Area.add_faces fs F + 2 * down fs F := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨x,y,z⟩ := f
    have e := a x y z List.mem_cons_self
    have k := ih fun i j l m => a i j l (List.mem_cons_of_mem _ m)
    simp only [down,mass,Area.add_faces,List.map_cons,List.sum_cons] at k ⊢
    rcases e with ⟨u,m|m⟩|⟨u,m⟩ <;> simp [mark,u,m] at k ⊢ <;> omega

theorem twice_extra (g : Surface G.edge Y fs) (h : chain G Y p r t₀ q t) :
    mass fs (mirror p r t₀ q t) = 2 + 2 * down fs (score p r t₀ q t) := by
  rw [convert fs (mirror p r t₀ q t) (score p r t₀ q t) ?_,net g h]
  intro x y z m
  have a : tri G x y z := g.1 _ m
  exact rule (SquareTurn.localize h.ab a) (SquareTurn.localize h.bc a)
    (SquareTurn.localize h.dc a) (SquareTurn.localize h.de a)

end Xinghan.Joint.MirrorFace
