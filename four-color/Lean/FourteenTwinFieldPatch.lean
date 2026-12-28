import FourteenTwinFieldBasic

/-! 逐点差确定一个整体连通分量。同步翻转的逆仍然用同一个分量。 -/

namespace Xinghan.Joint.TwinField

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

def patch (G : Graph V) (r : V → Bool) (ε : Bool) (u : V) :=
  Walk G.edge (fun x => r x = ε) u

theorem reaches (p r : V → Bool) (G : Graph V) (ε : Bool) (u : V) :
    region G p (shift p r) ε u = patch G r ε u := by
  have h : part p (shift p r) ε = fun x => r x = ε := by
    funext x
    simp only [part,shift]
    cases p x <;> cases r x <;> rfl
  unfold region
  rw [h]
  rfl

theorem contains (n : Supports G l) (i : u ∈ l)
    (k : patch G r ε u x) : x ∈ l := by
  cases k with
  | start => exact i
  | step _ a _ =>
    rcases a with m|m
    · exact (n.2 _ _ m).2
    exact (n.2 _ _ m).1

theorem preserve (n : Supports G l) (i : u ∈ l) (m : p ∈ switchCube l) :
    flipAt (patch G r ε u) p ∈ switchCube l := by
  refine member.mpr fun x h => ?_
  have d : ¬ patch G r ε u x := fun a => h (contains n i a)
  simp only [flipAt,d,ite_false,cube_off m h]

theorem pair_flip (P : V → Prop) (p r : V → Bool) :
    shift (flipAt P p) r = flipAt P (shift p r) := by
  funext x
  by_cases a : P x
  · simp only [shift,flipAt,a,ite_true]
    cases p x <;> cases r x <;> rfl
  simp [flipAt,shift,a]

def across (G : Graph V) (r p : V → Bool) :=
  admissible G p ∧ admissible G (shift p r)

theorem act (ε : Bool) (u : V) (a : across G r p) :
    across G r (flipAt (patch G r ε u) p) := by
  have h := AgreeSwitch.together a.1 a.2 ε u
  rw [reaches] at h
  exact ⟨h.1, by rw [pair_flip]; exact h.2⟩

theorem inverse (ε : Bool) (u : V) :
    across G r (flipAt (patch G r ε u) p) ↔ across G r p := by
  refine ⟨fun h => ?_,act _ _⟩
  simpa only [AgreeSwitch.twice] using act ε u h

end Xinghan.Joint.TwinField
