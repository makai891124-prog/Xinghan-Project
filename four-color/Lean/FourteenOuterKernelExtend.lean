import FourteenOuterKernelBoundary

/-! 用全核读数定义边界上的簇。凡在簇内恒同的任意一份边界报告，都可在同一张盘上同时实现。 -/

namespace Xinghan.Joint.OuterKernel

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

def label (D : List (Edge V)) (x : V) (p : { p : V → Bool // kernel D p }) := p.val x

def compatible (D : List (Edge V)) (Y : Seat → V) (ρ : Seat → Bool) :=
  ∀ i j, tied D (Y i) (Y j) → ρ i = ρ j

theorem same : label D x = label D y ↔ tied D x y := by
  exact ⟨fun h p a => congrFun h ⟨p,a⟩,fun h => funext fun p => h p.val p.property⟩

theorem on_labels (h : compatible D Y ρ) :
    ∃ g : ({p : V → Bool // kernel D p} → Bool) → Bool, ∀ i, g (label D (Y i)) = ρ i := by
  refine ⟨fun q => decide (∃ i, q = label D (Y i) ∧ ρ i = true),?_⟩
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j,k,f⟩
    exact (h i j (same.mp k)).trans f
  exact fun a => ⟨i,rfl,a⟩

theorem extend (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) :
    compatible D Y ρ ↔ ∃ p, kernel D p ∧ ∀ i, p (Y i) = ρ i := by
  constructor
  · intro h
    obtain ⟨g,b⟩ := on_labels h
    obtain ⟨ψ,t⟩ := KernelThreads.simultaneous (φ := family D) w j d u c (fun i => i.property)
    obtain ⟨p,k,z⟩ := boundary (weave t) g w j d u c
    exact ⟨p,k,fun i => (z i).trans (b i)⟩
  rintro ⟨p,k,h⟩ i j b
  exact (h i).symm.trans ((b p k).trans (h j))

end Xinghan.Joint.OuterKernel
