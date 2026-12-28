import FourteenTwinNumbersMixed

/-! 相邻两处和隔一处的分组在每个方向都能实现。由此得到逐处的乘积下界。 -/

namespace Xinghan.Joint.TwinNumbers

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

open SingleSeat (atOne)

theorem adjacent_positive (w : Completion.scene G s v Y fs) (o : Seat) :
    0 < A (cut G v) (s.erase v) (pos Y o) .s := by
  obtain ⟨p,k,e,f,i,j,l⟩ := WeakBoundary.source w o
  refine (present (cut_support w.supp) (w.wheel.view o)).mpr ⟨p,k,?_⟩
  funext a
  cases a <;> simp [trace,beside,atOne,next,e,f,i,j,l]

theorem diagonal_positive (w : Completion.scene G s v Y fs) (o : Seat) :
    0 < Dn (cut G v) (s.erase v) (pos Y o) .r := by
  obtain ⟨g,t⟩ := (w.views o).first
  have f (i) : g (pos Y o i) = Completion.tones (Xinghan.Shadow.raw i) := by
    simpa only [Function.comp_apply,Xinghan.Shadow.at_p] using t.chart.read i
  have k : Proper (cut G v).edge (fun x => ((g x).2,(g x).1)) := by
    intro x y e h
    exact t.proper x y e (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  refine (present (cut_support w.supp) (w.wheel.view o)).mpr ⟨_,WeakBoundary.split k,?_⟩
  funext i
  cases i <;> simp [trace,beyond,atSeat,next,atOne,f,Xinghan.Shadow.raw,Completion.tones]

theorem lower (n : Supports (cut G v) l) (w : Wheel G v Y) :
    let a := A (cut G v) l Y
    let b := S (cut G v) l Y
    a .s * a .t ≤ a .q * b .t + b .s * b .p := by
  have d : 0 ≤ Dn (cut G v) l Y .t := nonneg _ _ _ _
  have z : 0 ≤ Z (cut G v) l Y := nonneg _ _ _ _
  have k := pair_formula n w
  dsimp only at k ⊢
  have m := Int.mul_nonneg d z
  omega

theorem when_missing (n : Supports (cut G v) l) (w : Wheel G v Y)
    (h : S (cut G v) l Y .t = 0) :
    A (cut G v) l Y .s * A (cut G v) l Y .t ≤
    S (cut G v) l Y .s * S (cut G v) l Y .p := by
  have k := lower n w
  simpa only [h,Int.mul_zero,Int.zero_add] using k

end Xinghan.Joint.TwinNumbers
