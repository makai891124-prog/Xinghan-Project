import FourteenSlotsResult

/-! 给定两层嵌套区域，同时把两处割边写满。共用的割边方向一致。 -/

namespace Xinghan.Joint.TopCut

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

def paid (G : Graph V) (Y : Seat → V) (P W : V → V → Int) :=
  (∀ x y, small (W x y)) ∧
    (∀ x y, G.edge x y → W y x = -W x y) ∧ ∀ x y, (x,y) ∈ border Y → W x y = P x y

def saturates (D : List (Edge V)) (A : V → V → Prop) (W : V → V → Int) :=
  ∀ x y, (x,y) ∈ D ∨ (y,x) ∈ D → A x y → ¬A y x → W x y = 1

noncomputable def twoCuts (A B : V → V → Prop) (x y : V) :=
  if A x y ↔ A y x then sign B x y else sign A x y

theorem three (A B : V → V → Prop) (x y : V) : small (twoCuts A B x y) := by
  unfold small twoCuts sign hit
  grind only

theorem flips (A B : V → V → Prop) (x y : V) : twoCuts A B y x = -twoCuts A B x y := by
  unfold twoCuts sign
  grind only

theorem realizes (m : sheet G v Y fs) (d : insideList Y fs D)
    (b : ∀ x y, (x,y) ∈ border Y → small (P x y)) (s : ∀ x y, A x y → B x y) :
    ∃ W, paid (cut G v) Y P W ∧ saturates D A W ∧ saturates D B W := by
  let W := install Y D P (twoCuts A B)
  have r : paid (cut G v) Y P W :=
    ⟨is_small b (fun _ _ _ => three _ _ _ _),fun x y _ => reverses m d _ _ x y,
      fun _ _ i => on_rim m d i⟩
  have e (x y : V) (i : (x,y) ∈ D ∨ (y,x) ∈ D) : W x y = twoCuts A B x y := by
    rcases i with i|i
    · exact on_list i
    unfold W
    rw [reverses m d,on_list i,flips,Int.neg_neg]
  refine ⟨W,r,?_,?_⟩
  · intro x y i u v₁
    rw [e x y i]
    simp [twoCuts,sign,hit,u,v₁]
  intro x y i u v₁
  rw [e x y i]
  have j : ¬ A y x := fun k => v₁ (s _ _ k)
  unfold twoCuts sign hit
  grind only

theorem money (m : sheet G v Y fs) (d : insideList Y fs D) (r : region fs A)
    (c : paid (cut G v) Y P W) (t : saturates D A W) :
    request Y fs P (row W) A = capacity D A := by
  rw [FaceCuts.field r d c.2.2 (fun _ _ i => c.2.1 _ _ (OddFlow.edgeOf m d i))]
  apply total_on
  intro x y i
  have q := t x y (Or.inl i)
  have n := t y x (Or.inr i)
  have h := c.2.1 _ _ (OddFlow.edgeOf m d i)
  unfold send sign hit toll
  grind only

end Xinghan.Joint.TopCut
