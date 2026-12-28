import FourteenTopCutResult

/-! 先把异号面之间的边按正面方向全部写满，同号面之间写零。只在每张面留下一个整数差。 -/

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

def charge (P : V → V → Int) (f : Face V) : Int := 2 * polarity (P f.1 f.2.1)

def arrow (P : V → V → Int) (x y : V) : Int :=
  if P x y % 2 = P y x % 2 then 0 else polarity (P x y)

noncomputable def start (Y : Seat → V) (D : List (Edge V)) (R P : V → V → Int) :=
  install Y D R (arrow P)

noncomputable def residue (Y : Seat → V) (D : List (Edge V))
    (R P : V → V → Int) (f : Face V) :=
  charge P f - row (start Y D R P) f

theorem values (P : V → V → Int) (f : Face V) : double (charge P f) := by
  unfold charge double polarity
  split <;> omega

theorem signs (t : constantOn fs P) (i : f ∈ fs) (j : (x,y) ∈ sides f) :
    charge P f = 2 * polarity (P x y) := by
  obtain ⟨a,b,c⟩ := f
  have n : CyclicFace fs a b c := Or.inl i
  have r := t _ _ _ n
  have k := t _ _ _ (rotate n)
  simp only [sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at j
  change 2 * polarity (P a b) = _
  grind only

theorem legal (m : sheet G v Y fs) (d : insideList Y fs D)
    (p : ∀ x y, (x,y) ∈ border Y → small (R x y)) (P : V → V → Int) :
    paid (cut G v) Y R (start Y D R P) := by
  have a : bounded D (arrow P) := by
    intro x y _
    unfold arrow polarity small
    split
    · omega
    split <;> omega
  exact ⟨is_small p a,fun x y _ => reverses m d _ _ x y,fun _ _ i => on_rim m d i⟩

theorem entry (m : sheet G v Y fs) (d : insideList Y fs D)
    (i : (x,y) ∈ D ∨ (y,x) ∈ D) : start Y D R P x y = arrow P x y := by
  rcases i with i|i
  · exact on_list i
  unfold start
  rw [reverses m d,on_list i]
  unfold arrow polarity
  split <;> split <;> grind only

end Xinghan.Joint.Gap
