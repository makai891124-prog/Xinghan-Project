import FourteenInnerCountPlain

/-! 同一面表上的三个整数都能直接由接法得到。全核看总簇数，全同看内簇数，四比一再数独立外点。 -/

namespace Xinghan.Joint.InnerCount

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

noncomputable def allCount (G : Graph V) (v : V) (l : List V) (fs ts : List (Face V)) :=
  totalClasses fs (AdjacencySum.edges (cut G v) l) (surface G v l (ts.flatMap sides))

noncomputable def loops (G : Graph V) (v : V) (l : List V) (fs ts : List (Face V)) (Y : Seat → V) :=
  inner fs (AdjacencySum.edges (cut G v) l) (surface G v l (ts.flatMap sides)) Y

noncomputable def singles (G : Graph V) (v : V) (l : List V) (fs ts : List (Face V)) (Y : Seat → V) :=
  CornerPath.count fs (surface G v l (ts.flatMap sides)) Y

theorem all (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    weight (s.erase v) ts = 2 ^ allCount G v (s.erase v) fs ts := by
  obtain ⟨a,b,h,c,k⟩ := CornerPath.from_faces w u
  unfold allCount
  rw [← AngleCount.kernel_count w a b h c]
  apply SignedSum.change
  intro p _
  rw [k]

theorem plain_count (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    constantWeight (s.erase v) ts Y = 2 ^ (loops G v (s.erase v) fs ts Y + 1) := by
  obtain ⟨a,b,h,c,k⟩ := CornerPath.from_faces w u
  unfold loops
  rw [← natural w a b h c]
  apply SignedSum.change
  intro p _
  rw [k]
  simp only [mark]
  split <;> split <;> split <;> grind only

theorem four_one (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    MarkedFaces.localWeight (s.erase v) ts (minority Y) =
      singles G v (s.erase v) fs ts Y * 2 ^ (loops G v (s.erase v) fs ts Y + 1) := by
  rw [SingleSeat.exact w u,CornerPath.number w u,plain_count w u]
  rfl

theorem total (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    allCount G v (s.erase v) fs ts =
      RimRank.degrees (ts.flatMap sides) Y + (loops G v (s.erase v) fs ts Y + 1) := by
  apply RimSpace.inject
  rw [← all w u,RimRank.exact w u,plain_count w u,← Int.pow_add]

theorem complementary (w : Completion.scene G s v Y fs) (d : BoundaryMass.divide fs ts us) :
    loops G v (s.erase v) fs ts Y = loops G v (s.erase v) fs us Y := by
  have t := BoundaryMass.preserved (l := s.erase v) w d
  rw [plain_count w (BoundaryMass.left_sub d),
    plain_count w (BoundaryMass.left_sub (BoundaryMass.symm d))] at t
  exact Nat.succ.inj (RimSpace.inject t)

end Xinghan.Joint.InnerCount
