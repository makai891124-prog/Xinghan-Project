import FourteenAngleFieldDefine

/-! 任意一份逐角接合的标价均能积成原核中的顶点报告，保持所有边差并同时对齐边界。 -/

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

theorem backward (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) (M : Weave Bool V fs D) :
    ∃ p ∈ switchCube (s.erase v), kernel D p ∧ represents (cut G v) Y M p := by
  obtain ⟨q,a,h⟩ := OuterKernel.integrate M one w j d u c
  let r : Seat → Bool := fun i => M.base (Y i) ^^ q (Y i)
  have k (i : Seat) : r (next i) = r i := by
    obtain ⟨t,b⟩ := M.outside _ _ (CutPath.actual w i).2
    have l := h _ _ ((cut G v).symm (w.wheel.edge i))
    rw [along,t,b] at l
    exact OuterKernel.xor_of_diff l
  have z := OuterKernel.offset (r .p) q c a
  have e : Supports (cut G v) (s.erase v) := cut_support w.supp
  obtain ⟨p,m,t⟩ := cube_matches (s.erase v) (fun x => q x ^^ r .p)
  refine ⟨p,m,?_,?_,?_⟩
  · intro x
    have g : row D (SignedSum.opposite p) x =
        row D (SignedSum.opposite (fun y => q y ^^ r .p)) x := by
      apply total_on
      intro i l b
      obtain ⟨f,g⟩ := e.2 _ _ ((j i l).mp (.inl (u.subset b)))
      simp only [SignedSum.opposite,t _ f,t _ g]
    rw [g]
    exact z _
  · intro i
    rw [t _ (OuterKernel.rim w i),← OuterKernel.common k i]
    simp [r,Bool.xor_comm]
  intro x y g
  obtain ⟨i,l⟩ := e.2 _ _ g
  rw [t _ i,t _ l,flip_both]
  exact xor_bit (h x y g)

end Xinghan.Joint.AngleField
