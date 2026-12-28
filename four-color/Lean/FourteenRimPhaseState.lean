import FourteenClockVolumeResult

/-! 沿五条外圈边，各取一个实际第三点。两份相容的隔位报告在这五处各有两种可能，依照边界顺序给它们各标一位。 -/

namespace Xinghan.Joint.RimPhase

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
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
variable {Z U : Seat → V} {ρ τ : Seat → Bool} {i₁ i₂ : Seat}

def fringe (G : Graph V) (Y Z : Seat → V) :=
  ∀ i, tri G (Y i) (Y (next i)) (Z i)

structure state (G : Graph V) (Y : Seat → V) (p q : V → Bool) : Prop where
  left : trace Y p = beyond .p
  right : trace Y q = beyond .r
  ok : compatible G p q

def phase (Z : Seat → V) (p q : V → Bool) : Seat → Bool
  | .p => p (Z .p)
  | .q => !p (Z .q)
  | .r => !q (Z .r)
  | .s => p (Z .s)
  | .t => !p (Z .t)

theorem spokes (a : fringe G Y Z) (b : state G Y p q) (i : Seat) :
    (p (Z i),q (Z i)) ≠ (beyond .p i,beyond .r i) ∧
    (p (Z i),q (Z i)) ≠ (beyond .p (next i),beyond .r (next i)) := by
  have k := LongChain.read b.ok
  have u (j) : (p (Y j),q (Y j)) = (beyond .p j,beyond .r j) :=
    Prod.ext (congrFun b.left j) (congrFun b.right j)
  rw [← u,← u]
  exact ⟨k _ _ (a i).2.2,k _ _ (G.symm (a i).2.1)⟩

theorem boundary (a : fringe G Y Z) (b : state G Y p q) :
    q (Z .p) = (!p (Z .p)) ∧ q (Z .q) = (!p (Z .q)) ∧
    p (Z .r) = true ∧ q (Z .s) = p (Z .s) ∧ q (Z .t) = true := by
  have h₀ := spokes a b .p
  have h₁ := spokes a b .q
  have h₂ := spokes a b .r
  have h₃ := spokes a b .s
  have h₄ := spokes a b .t
  simp only [TwinNumbers.beyond,SingleSeat.atOne,atSeat,next] at h₀ h₁ h₂ h₃ h₄
  simp at h₀ h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases e : p (Z .p)
    · exact h₀.1 e
    exact h₀.2 e
  · cases e : p (Z .q)
    · exact h₁.2 e
    exact h₁.1 e
  · cases e : p (Z .r)
    · exact False.elim (Bool.false_ne_true ((h₂.2 e).symm.trans (h₂.1 e)))
    rfl
  · cases e : p (Z .s)
    · exact h₃.1 e
    exact h₃.2 e
  cases e : p (Z .t)
  · exact h₄.2 e
  exact h₄.1 e

end Xinghan.Joint.RimPhase
