import FourteenTwinFieldResult

/-! 仅凭两份报告在五处的异同，就能在异同分区中找到一簇恰好碰到外圈一处。 -/

namespace Xinghan.Joint.CrossBalance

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

def mask : Seat → Bool
  | .p | .s => true
  | _ => false

theorem apart (h : patch G r ε u x) : r x = ε := by
  cases h with
  | start a => exact a
  | step _ _ a => exact a

theorem alone (w : Wheel G v Y) (a : trace Y r = mask) :
    (∀ i, patch (cut G v) r true (Y .p) (Y i) ↔ i = .p) ∨
    (∀ i, patch (cut G v) r false (Y .t) (Y i) ↔ i = .t) := by
  have m (i) : r (Y i) = mask i := congrFun a i
  have e : r (Y .p) = true := m _
  have f : r (Y .q) = false := m _
  have g : r (Y .r) = false := m _
  have j : r (Y .s) = true := m _
  have k : r (Y .t) = false := m _
  by_cases h : patch (cut G v) r true (Y .p) (Y .s)
  · right
    have n : ¬patch (cut G v) r false (Y .t) (Y .q) := by
      intro z
      refine LiftWalk.rim_separate w ⟨_,_,h,reverse_walk z,?_⟩
      intro x b c
      exact Bool.false_ne_true (c.symm.trans b)
    have o : ¬patch (cut G v) r false (Y .t) (Y .r) :=
      fun z => n (.step z (.inr (w.edge .q)) f)
    have u (x) (i : r x = true) : ¬patch (cut G v) r false (Y .t) x :=
      fun z => Bool.false_ne_true ((apart z).symm.trans i)
    have l : patch (cut G v) r false (Y .t) (Y .t) := .start k
    intro i
    cases i <;> simp [u _ e,u _ j,n,o,l]
  left
  have u (x) (i : r x = false) : ¬patch (cut G v) r true (Y .p) x :=
    fun z => Bool.false_ne_true (i.symm.trans (apart z))
  have l : patch (cut G v) r true (Y .p) (Y .p) := .start e
  intro i
  cases i <;> simp [l,h,u _ f,u _ g,u _ k]

theorem unchanged (i : Seat) (ρ τ : Seat → Bool) :
    shift (turn i ρ) (turn i τ) = shift ρ τ := by
  funext j
  by_cases m : j = i
  · simp only [shift,turn,flipAt,m,ite_true]
    cases ρ i <;> cases τ i <;> rfl
  simp [turn,shift,flipAt,m]

theorem commute (ρ : Seat → Bool) : turn .p (turn .t ρ) = turn .t (turn .p ρ) := by
  funext i
  cases i <;> simp [turn,flipAt]

end Xinghan.Joint.CrossBalance
