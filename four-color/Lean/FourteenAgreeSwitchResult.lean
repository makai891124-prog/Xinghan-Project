import FourteenAgreeSwitchLocal

/-! 整片翻动时，碰到它的三角形全部改读另一份标价或其反号。因而两份报告可以同步手术。 -/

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

theorem inject (b : Bool) {a c : Bool} (n : a ≠ c) : (a ^^ b) ≠ (c ^^ b) := by
  cases b <;> simp [n]

theorem change (a : admissible G p) (b : admissible G q) (ε : Bool) (u : V) :
    admissible G (flipAt (region G p q ε u) p) := by
  intro x y z t
  have k : ∀ m, region G p q ε u m → (m = x ∨ G.edge m x) → (m = y ∨ G.edge m y) →
      (m = z ∨ G.edge m z) →
      (flipAt (region G p q ε u) p x ≠ flipAt (region G p q ε u) p y ∨
        flipAt (region G p q ε u) p y ≠ flipAt (region G p q ε u) p z) := by
    intro m h e f g
    rw [copy h e,copy h f,copy h g]
    exact (b x y z t).imp (inject _) (inject _)
  by_cases i : region G p q ε u x
  · exact k x i (.inl rfl) (.inr t.1) (.inr (G.symm t.2.2))
  by_cases j : region G p q ε u y
  · exact k y j (.inr (G.symm t.1)) (.inl rfl) (.inr t.2.1)
  by_cases l : region G p q ε u z
  · exact k z l (.inr t.2.2) (.inr (G.symm t.2.1)) (.inl rfl)
  simpa only [flipAt,i,j,l,ite_false] using a x y z t

theorem twice (P : V → Prop) (p : V → Bool) : flipAt P (flipAt P p) = p := by
  funext x
  by_cases h : P x <;> simp [flipAt,h]

theorem together (a : admissible G p) (b : admissible G q) (ε : Bool) (u : V) :
    admissible G (flipAt (region G p q ε u) p) ∧
    admissible G (flipAt (region G p q ε u) q) := by
  exact ⟨change a b _ _,by rw [region_same]; exact change b a _ _⟩

theorem after (P : V → Prop) (p q : V → Bool) (ε : Bool) :
    part (flipAt P p) (flipAt P q) ε = part p q ε := by
  funext x
  by_cases h : P x
  · simp only [part,flipAt,h,ite_true]
    cases p x <;> cases q x <;> rfl
  simp [part,flipAt,h]

theorem stable (p q : V → Bool) (ε : Bool) (u : V) :
    let P := region G p q ε u
    region G (flipAt P p) (flipAt P q) ε u = P := by
  let P := region G p q ε u
  change region G (flipAt P p) (flipAt P q) ε u = P
  funext x
  unfold region
  rw [after]
  rfl

end Xinghan.Joint.AgreeSwitch
