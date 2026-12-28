import FourteenGapScore

/-! 一张面表上的条件变为一簇簇同号面上的整数和。仅检查不割开同号边且朝外正向的区域。 -/

namespace Xinghan.Joint.Gap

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
open Xinghan.Joint.FaceParity (diff)
open Xinghan.Joint.SquareStep (pairOnly)
open Xinghan.Joint.Slots (choice includes completion lone compatibleWith)
variable {R : V → V → Int} {θ : Int}
open Xinghan.Joint.TopCut (front checks saturates paid)
open Xinghan.Joint.Prescribe (polarity)

def balanced (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) (R P : V → V → Int) :=
  mass fs (residue Y D R P) allSides = 0 ∧
    ∀ A, region fs A → front fs D (charge P) A → mass fs (residue Y D R P) A ≤ 0

theorem all_zero (D : List (Edge V)) : capacity D allSides = 0 := by
  unfold capacity
  rw [← total_zero D]
  apply total_on
  intro x y _
  simp [toll,allSides]

theorem exact (m : sheet G v Y fs) (d : insideList Y fs D)
    (p : ∀ x y, (x,y) ∈ border Y → small (R x y)) (t : constantOn fs P) :
    attainable Y fs D R (charge P) ↔ balanced Y fs D R P := by
  have g := score m d p t (all_region _) (by intro _ _ _ _ _ _; simp [allSides])
  rw [all_zero,Int.sub_zero] at g
  rw [TopCut.enough m d p (fun f _ => values P f)]
  unfold checks balanced
  rw [g]
  refine and_congr_right (fun _ => ?_)
  exact forall_congr' (fun _ => forall_congr' (fun a => forall_congr' (fun b => by
    have k := score m d p t a b
    omega)))

theorem ports (m : sheet G v Y fs) (d : insideList Y fs D)
    (t : constantOn fs P) (i : Seat) :
    balanced Y fs D (inlet Y i) P ↔
      ∃ W, narrow (cut G v) fs W ∧ feeds Y i W ∧ ∀ f ∈ fs, row W f = charge P f := by
  rw [← exact m d (fun x y _ => PortField.unit Y i x y) t,← PortField.precise m d,
    PortField.criterion m.wheel]
  exact (and_iff_right (show ∀ f ∈ fs, double (charge P f) from fun f _ => values _ f)).symm

end Xinghan.Joint.Gap
