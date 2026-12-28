import FourteenAngleFilterCount

/-! 一个三角面上的两条边差已经能识别全同。所有真实面和外圈一起接回角读数，不必再取顶点报告。 -/

namespace Xinghan.Joint.AngleFilter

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

def varied (M : Weave Bool V fs D) (f : Face V) :=
  M.first f.1 f.2.1 ≠ M.last f.1 f.2.1 ∨
  M.first f.2.1 f.2.2 ≠ M.last f.2.1 f.2.2

def allowed (M : Weave Bool V fs D) (Y : Seat → V) :=
  (level Y M.base = 3 ∨ level Y M.base = -3) ∧ ∀ f ∈ fs, varied M f

theorem pair {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) : a ≠ b ↔ c ≠ d := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | simp

theorem at_face (w : Completion.scene G s v Y fs) (a : represents (cut G v) Y M p) (m : f₁ ∈ fs) :
    varied M f₁ ↔ varies p f₁ := by
  obtain ⟨x,y,z⟩ := f₁
  obtain ⟨h,k,_⟩ := FiveProbes.triangle w (x := x) (y := y) (z := z) (.inl (.inl m))
  exact or_congr (pair (a.2 x y h).symm) (pair (a.2 y z k).symm)

theorem same (w : Completion.scene G s v Y fs) (a : represents (cut G v) Y M p) :
    allowed M Y ↔ retained fs Y p := by
  have h : level Y M.base = level Y p := by simp only [level,five,a.1]
  rw [allowed,retained,h]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun m => at_face w a m

noncomputable def choices (fs : List (Face V)) (E D : List (Edge V)) (Y : Seat → V) :=
  acc (switchCube (labels E (classes fs D))) (fun k => mark (allowed (readAs (classes fs D) k) Y))

theorem all (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    amount (s.erase v) fs ts Y =
    choices fs (AdjacencySum.edges (cut G v) (s.erase v))
      (surface G v (s.erase v) (ts.flatMap sides)) Y := by
  obtain ⟨a,b,h,c,k⟩ := CornerPath.from_faces w u
  have r := count w a b h c (retained fs Y) (fun M => allowed M Y) (fun _ _ t => same w t)
  rw [amount,choices,← r]
  apply SignedSum.change
  intro p _
  rw [k]

end Xinghan.Joint.AngleFilter
