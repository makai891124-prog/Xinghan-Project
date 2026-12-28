import FourteenSingleFrameSpread

/-! 给定标记后，任选一面校准标价的奇偶，其余各面的奇偶都唯一。 -/

namespace Xinghan.Joint.SingleFrame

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}
open Xinghan.Joint.PortPairs
open Xinghan.Joint.SquareStep (label centered)
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.Directed (path)
open Xinghan.Joint.CommonEdge (compatible cutSide)
open Xinghan.Joint.FaceSwitch (inner off fee over possible change)
open Xinghan.Joint.RouteCost (accepts trip atLeast)
variable {p₁ : V → Int}
open Xinghan.Joint.FaceSwitch (avoids)
open Xinghan.Joint.GrowRegion (bypass)
open Xinghan.Joint.FaceSwitch (adjust)
variable {P₁ : V → V → Int}
open Xinghan.Joint.BinaryRows (works)
variable {L : (V → V → Int) → Int} {T : V → V → Int}
open Xinghan.Joint.Forms (probe vanishes constantOn dot)
open Xinghan.Joint.FaceParity (countAt thin mixed)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.OddFlow (payment)
open Xinghan.Joint.ParityMarks (reads)
variable {ν : V → Bool}
open Xinghan.Joint.Prescribe (fits realized)

theorem rigid (m : Completion.scene G s v Y fs) (d : insideList Y fs D)
    (r : reads fs D T P) (t : reads fs D T U) (i : (x,y) ∈ fs.flatMap sides)
    (j : (a,b) ∈ fs.flatMap sides) : (P a b - U a b) % 2 = (P x y - U x y) % 2 := by
  let A (u w : V) := (P u w - U u w) % 2 = (P x y - U x y) % 2
  have h : region fs A := by
    intro l k w n
    unfold A
    rw [r.1 _ _ _ n,t.1 _ _ _ n]
  have k : crosses D A := by
    intro l k e
    have z := (r.2 _ _ e).trans (t.2 _ _ e).symm
    unfold A
    omega
  exact spread (A:=A) m d k h i rfl j

theorem agreement (m : Completion.scene G s v Y fs) (d : insideList Y fs D)
    (r : reads fs D T P) (t : reads fs D T U) (i : (x,y) ∈ fs.flatMap sides)
    (k : P x y % 2 = U x y % 2) (j : (a,b) ∈ fs.flatMap sides) : P a b % 2 = U a b % 2 := by
  have z := rigid m d r t i j
  omega

theorem opposite (r : reads fs D T P) : reads fs D T (fun x y => P x y + 1) := by
  constructor
  · intro x y z n
    simp only [r.1 _ _ _ n]
  intro x y i
  have j := r.2 _ _ i
  dsimp only
  omega

theorem normalize (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : routes fs Y D T) (x y : V) (k : Int) :
    ∃ P, reads fs D T P ∧ P x y % 2 = k % 2 := by
  obtain ⟨P,t⟩ := (ParityMarks.exact m d).mp r
  by_cases h : P x y % 2 = k % 2
  · exact ⟨P,t,h⟩
  exact ⟨_,opposite t,by omega⟩

end Xinghan.Joint.SingleFrame
