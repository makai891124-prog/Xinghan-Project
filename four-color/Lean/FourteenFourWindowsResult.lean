import FourteenFourWindowsJoint

/-! 把四个窗口落实到连续的六份真实报告中。第一份与最后一份只规定边界相同，内部可以完全不同。 -/

namespace Xinghan.Joint.FourWindows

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

open Exterior (Point Six delta minors pf volume rim tile tiles pairs)

variable {J : V → Point} {X Z : Six} {P Q R : Point}

variable {T M' N' : Point}

open FourDirections (independent sameBit)
variable {J₁ J₂ J₃ J₄ : V → Int} {ω₀ ω₁ ω₂ ω₃ : Seat → Bool}

open FourChart (bundle carries found spans)
open SquareTurn (combine compatible clean)
open TetherArea (reads tiedTo whole)
variable {w₀ w₁ w₂ w₃ w₄ w₅ w₆ w₇ : V → Bool}
  {Q R' : V → Prop}
open Chambers (tri)

open ClockSheet (actual hit double)

structure run (G : Graph V) (Y : Seat → V) (w₀ w₁ w₂ w₃ w₄ w₅ : V → Bool) : Prop where
  chain : MirrorFace.chain G Y w₀ w₁ w₂ w₃ w₄
  finish : trace Y w₅ = beyond .p
  close : compatible G w₄ w₅

def records (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (w₀ w₁ w₂ w₃ w₄ w₅ : V → Bool) :=
  witness G Y fs ⟨w₀,w₁,w₂⟩ ⟨w₁,w₂,w₃⟩ ⟨w₂,w₃,w₄⟩ ⟨w₃,w₄,w₅⟩

theorem clocks (k : sheet G v Y fs) (z : run (cut G v) Y w₀ w₁ w₂ w₃ w₄ w₅) :
    records (cut G v) Y fs w₀ w₁ w₂ w₃ w₄ w₅ := by
  have e := z.chain
  have u := LongChain.reverse e.dc
  refine joint (ω₀ := beside .t) (ω₁ := beside .q) (ω₂ := beside .s) (ω₃ := beside .p)
    k ⟨e.ab,e.bc⟩ ⟨e.bc,u⟩ ⟨u,e.de⟩ ⟨e.de,z.close⟩ ?_ ?_ ?_ ?_ ?_
  · funext i
    change ((trace Y w₀ i ^^ trace Y w₁ i) ^^ trace Y w₂ i) = _
    rw [e.a,e.b,e.c]
    cases i <;> rfl
  · funext i
    change ((trace Y w₁ i ^^ trace Y w₂ i) ^^ trace Y w₃ i) = _
    rw [e.b,e.c,e.d]
    cases i <;> rfl
  · funext i
    change ((trace Y w₂ i ^^ trace Y w₃ i) ^^ trace Y w₄ i) = _
    rw [e.c,e.d,e.e]
    cases i <;> rfl
  · funext i
    change ((trace Y w₃ i ^^ trace Y w₄ i) ^^ trace Y w₅ i) = _
    rw [e.d,e.e,z.finish]
    cases i <;> rfl
  rfl

theorem necessary (m : Completion.scene G s v Y fs) (d : ¬DoubleUse G v) :
    ∃ w₀ w₁ w₂ w₃ w₄ w₅, run (cut G v) Y w₀ w₁ w₂ w₃ w₄ w₅ ∧
      w₀ ≠ w₅ ∧ records (cut G v) Y fs w₀ w₁ w₂ w₃ w₄ w₅ := by
  obtain ⟨p,r,u,i,j⟩ := LongChain.source m
  obtain ⟨e,q,t,z⟩ := LongChain.build m.wheel d u i j
  obtain ⟨p',a,b⟩ := LongChain.next_start m.wheel d z
  have f : run (cut G v) Y p r e q t p' := ⟨z,a,LongChain.reverse b⟩
  refine ⟨_,_,_,_,_,_,f,?_,clocks (StripFlow.underlying m) f⟩
  intro h
  exact SquareTurn.five_open m.shortest.1 z.a z.d z.b z.e z.c z.ab z.bc z.dc z.de (h.symm ▸ b)

end Xinghan.Joint.FourWindows
