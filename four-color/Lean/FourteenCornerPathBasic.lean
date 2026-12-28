import FourteenMiddleMassResult

/-! 把基准点和有向边的两个角先分开。仅用转角、过边和接到外侧三个局部动作定义路径。 -/

namespace Xinghan.Joint.CornerPath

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

inductive Slot (V : Type) where
  | base (x : V)
  | first (x y : V)
  | last (x y : V)

open Slot

inductive joined (fs : List (Face V)) (D : List (Edge V)) : Slot V → Slot V → Prop
  | refl (i : Slot V) : joined fs D i i
  | reverse {i j : Slot V} : joined fs D i j → joined fs D j i
  | concat {i j k : Slot V} : joined fs D i j → joined fs D j k → joined fs D i k
  | turn {x y z : V} : CyclicFace fs x y z → joined fs D (last x y) (first y z)
  | enter {x y : V} : (x,y) ∉ fs.flatMap sides → joined fs D (first x y) (Slot.base x)
  | exit {x y : V} : (x,y) ∉ fs.flatMap sides → joined fs D (last x y) (Slot.base y)
  | cross₁ {x y : V} : link D x y → joined fs D (first x y) (first y x)
  | cross₂ {x y : V} : link D x y → joined fs D (last x y) (last y x)
  | stay₁ {x y : V} : ¬ link D x y → joined fs D (first x y) (last y x)
  | stay₂ {x y : V} : ¬ link D x y → joined fs D (last x y) (first y x)

variable {i₀ j₀ k₀ : Slot V}

def value (M : Weave R V fs D) : Slot V → R
  | Slot.base x => M.base x
  | first x y => M.first x y
  | last x y => M.last x y

theorem constant (M : Weave R V fs D) (a : joined fs D i₀ j₀) :
    value M i₀ = value M j₀ := by
  induction a with
  | refl _ => rfl
  | reverse _ h => exact h.symm
  | concat _ _ h k => exact h.trans k
  | turn t => exact M.corner _ _ _ t
  | enter h => exact (M.outside _ _ h).1
  | exit h => exact (M.outside _ _ h).2
  | cross₁ h => exact (M.cross _ _ h).1
  | cross₂ h => exact (M.cross _ _ h).2
  | stay₁ h => exact (M.stay _ _ h).1
  | stay₂ h => exact (M.stay _ _ h).2

theorem same (h : joined fs D i₀ j₀) : joined fs D i₀ = joined fs D j₀ :=
  funext fun _ => propext ⟨fun b => .concat (.reverse h) b,fun b => .concat h b⟩

def classes (fs : List (Face V)) (D : List (Edge V)) :
    Weave (Slot V → Prop) V fs D where
  base x := joined fs D (Slot.base x)
  first x y := joined fs D (first x y)
  last x y := joined fs D (last x y)
  corner _ _ _ t := same (.turn t)
  outside _ _ h := ⟨same (.enter h),same (.exit h)⟩
  cross _ _ h := ⟨same (.cross₁ h),same (.cross₂ h)⟩
  stay _ _ h := ⟨same (.stay₁ h),same (.stay₂ h)⟩

theorem equivalent :
    value (classes fs D) i₀ = value (classes fs D) j₀ ↔ joined fs D i₀ j₀ := by
  refine ⟨fun h => ?_,constant _⟩
  have k (i : Slot V) : value (classes fs D) i = joined fs D i := by cases i <;> rfl
  rw [k,k] at h
  rw [h]
  exact .refl _

end Xinghan.Joint.CornerPath
