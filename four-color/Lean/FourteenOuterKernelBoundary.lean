import FourteenOuterKernelRecover

/-! 沿盘外部把顶点势对齐。所有边界点共用一个校准位，偶度保证校准以后仍在核中。 -/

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

theorem xor_of_diff {a b c d : Bool}
    (h : (one a-one b)%2 = (one c-one d)%2) : (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

theorem common {r : Seat → Bool} (h : ∀ i, r (next i) = r i) :
    ∀ i, r i = r .p := by
  have a := h .p
  have b := h .q
  have c := h .r
  have d := h .s
  simp only [next] at a b c d
  intro i
  cases i <;> grind only

theorem offset (m : Bool) (q : V → Bool) (c : closed D) (h : kernel D q) :
    kernel D (fun x => q x ^^ m) := by
  cases m
  · simpa using h
  exact (Probes.shift_kernel (p := fun _ => true) c q).mpr h

theorem boundary (M : Weave R V fs D) (g : R → Bool)
    (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) :
    ∃ p, kernel D p ∧ ∀ i, p (Y i) = g (M.base (Y i)) := by
  obtain ⟨q,a,h⟩ := integrate M (fun b => one (g b)) w j d u c
  let r : Seat → Bool := fun i => g (M.base (Y i)) ^^ q (Y i)
  have k (i : Seat) : r (next i) = r i := by
    obtain ⟨t,b⟩ := M.outside _ _ (CutPath.actual w i).2
    have l := h _ _ ((cut G v).symm (w.wheel.edge i))
    rw [along,t,b] at l
    exact xor_of_diff l
  refine ⟨_,offset (r .p) q c a,?_⟩
  intro i
  rw [← common k i]
  simp [r,Bool.xor_comm]

end Xinghan.Joint.OuterKernel
