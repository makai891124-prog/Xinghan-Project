import FourteenTetherAreaResult

/-! 把真正的着色换成可拼接的二值报告。沿首位的完整分量翻转第二位，保留所有边的约束。 -/

namespace Xinghan.Joint.LongChain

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

variable {P₂ : V → Prop}

theorem read (a : compatible G p q) :
    Proper G.edge (fun x => (p x,q x)) := by
  intro x y e k
  exact (a _ _ e).elim (fun h => h (congrArg Prod.fst k)) (fun h => h (congrArg Prod.snd k))

theorem reverse (a : compatible G p q) : compatible G q p :=
  fun x y e => (a x y e).symm

theorem change (a : compatible G p q) (u : V) (ε : Bool) :
    compatible G p (flipAt (patch G p ε u) q) := by
  intro x y e
  by_cases h : p x = p y
  · have k := (a _ _ e).resolve_left (not_not.mpr h)
    right
    have m : patch G p ε u x ↔ patch G p ε u y :=
      ⟨fun b => .step b (.inl e) (h.symm.trans (CrossBalance.apart b)),
       fun b => .step b (.inr e) (h.trans (CrossBalance.apart b))⟩
    by_cases d : patch G p ε u y <;> simp [flipAt,m,d,k]
  exact .inl h

theorem invert (a : compatible G p q) : compatible G p (fun x => !q x) := by
  intro x y e
  simpa [SquareTurn.apart] using (a x y e)

theorem source (w : Completion.scene G s v Y fs) :
    ∃ p r, trace Y p = beyond .p ∧ trace Y r = beyond .r ∧ compatible (cut G v) p r := by
  obtain ⟨g,h⟩ := (w.views .p).first
  have d (i) : g (Y i) = Completion.tones (Xinghan.Shadow.raw i) := by
    simpa only [pos,Function.comp_apply,Xinghan.Shadow.at_p] using h.chart.read i
  refine ⟨fun x => (g x).1 ^^ (g x).2,fun x => (g x).1,?_,?_,?_⟩
  · funext i
    simp only [trace,d]
    cases i <;> rfl
  · funext i
    simp only [trace,d]
    cases i <;> rfl
  intro x y e
  by_cases k : (g x).1 = (g y).1
  · left
    intro z
    exact h.proper x y e (Prod.ext k ((AngleField.both z).mp k))
  exact .inr k

end Xinghan.Joint.LongChain
