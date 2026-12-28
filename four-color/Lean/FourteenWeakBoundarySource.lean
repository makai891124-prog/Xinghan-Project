import FourteenAgreeSwitchResult

/-! 把一组标准色表压成一位，后三点中的末两处读一。所有三角形均保有两种读数。 -/

namespace Xinghan.Joint.WeakBoundary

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

def pairAt (G : Graph V) (Y : Seat → V) (p : V → Bool) :=
  admissible G p ∧ p (Y .p) = false ∧ p (Y .q) = false ∧ p (Y .r) = false ∧
    p (Y .s) = true ∧ p (Y .t) = true

def available (G : Graph V) (Y : Seat → V) (o : Seat) :=
  ∃ p, admissible G p ∧ ∀ i, p (Y i) = SingleSeat.atOne o i

theorem split (g : Proper G.edge α₁) : admissible G (fun x => (α₁ x).2) := by
  intro x y z t
  by_cases e : (α₁ x).2 = (α₁ y).2
  · right
    intro k
    have a : (α₁ x).1 ≠ (α₁ y).1 := fun q => g x y t.1 (Prod.ext q e)
    have b : (α₁ y).1 ≠ (α₁ z).1 := fun q => g y z t.2.1 (Prod.ext q k)
    exact g z x t.2.2 (Prod.ext (Gauge.bit_unique b (Ne.symm a)) (e.trans k).symm)
  exact .inl e

theorem source (w : Completion.scene G s v Y fs) (o : Seat) :
    ∃ p, pairAt (cut G v) (pos Y o) p := by
  obtain ⟨g,t⟩ := (w.views o).first
  have f (i) : g (pos Y o i) = Completion.tones (Xinghan.Shadow.raw i) := by
    simpa only [Function.comp_apply,Xinghan.Shadow.at_p] using t.chart.read i
  refine ⟨_,split t.proper,?_⟩
  simp [f,Xinghan.Shadow.raw,Completion.tones]

theorem shifted {o : Seat} : pos (pos Y o) .q = pos Y (next o) := by
  funext i
  exact congrArg Y (Xinghan.Shadow.reindex o .q i).symm

theorem move {o j : Seat} : available G (pos Y o) j ↔ available G Y (atSeat o j) := by
  have k (a b : Seat) : atSeat o a = atSeat o b ↔ a = b := by
    refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
    exact (Xinghan.Shadow.undo o a).symm.trans
      ((congrArg (atSeat (Xinghan.Shadow.back o)) h).trans (Xinghan.Shadow.undo o b))
  constructor
  · rintro ⟨p,t,h⟩
    refine ⟨p,t,fun i => ?_⟩
    generalize e : atSeat (Xinghan.Shadow.back o) i = z
    have f : i = atSeat o z := by rw [← e,Xinghan.Shadow.redo]
    rw [f]
    change p (pos Y o z) = _
    simp [h,SingleSeat.atOne,k]
  rintro ⟨p,t,h⟩
  exact ⟨p,t,fun i => by simp [pos,h,SingleSeat.atOne,k]⟩

end Xinghan.Joint.WeakBoundary
