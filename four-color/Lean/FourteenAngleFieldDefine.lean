import FourteenCornerPathResult

/-! 一份角上的二值读数与一份顶点报告怎样相认。只比较外环基准和每一条真实边上的差。 -/

namespace Xinghan.Joint.AngleField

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

def readAs (M : Weave R V fs D) (b : R → Bool) : Weave Bool V fs D where
  base x := b (M.base x)
  first x y := b (M.first x y)
  last x y := b (M.last x y)
  corner _ _ _ f := congrArg b (M.corner _ _ _ f)
  outside _ _ f := ⟨congrArg b (M.outside _ _ f).1,congrArg b (M.outside _ _ f).2⟩
  cross _ _ f := ⟨congrArg b (M.cross _ _ f).1,congrArg b (M.cross _ _ f).2⟩
  stay _ _ f := ⟨congrArg b (M.stay _ _ f).1,congrArg b (M.stay _ _ f).2⟩

theorem reading (M : Weave R V fs D) (b : R → Bool) (i : Slot V) :
    value (readAs M b) i = b (value M i) := by cases i <;> rfl

def represents (G : Graph V) (Y : Seat → V) (M : Weave Bool V fs D) (p : V → Bool) :=
  (∀ i, p (Y i) = M.base (Y i)) ∧
  ∀ x y, G.edge x y → (p x ^^ p y) = (M.first x y ^^ M.last x y)

theorem forward (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) (a : kernel D p) :
    ∃ M : Weave Bool V fs D, represents (cut G v) Y M p := by
  obtain ⟨ψ,t⟩ := KernelThreads.simultaneous (φ := family D) w j d u c (fun i => i.property)
  refine ⟨readAs (weave t) (fun r => r ⟨p,a⟩),fun _ => rfl,fun x y _ => ?_⟩
  exact congrFun (KernelThreads.compare t x y).symm ⟨p,a⟩

theorem xor_bit {a b c d : Bool}
    (h : (one a-one b)%2 = (one c-one d)%2) : (c ^^ d) = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

theorem flip_both (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by
  simp [Bool.xor_comm,Bool.xor_left_comm]

end Xinghan.Joint.AngleField
