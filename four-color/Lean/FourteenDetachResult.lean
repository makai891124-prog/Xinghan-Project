import FourteenDetachMinimal

/-! 先限定只许删标记。任给一份可行标记，里面都能抽出使异号面连通的一份。 -/

namespace Xinghan.Joint.Detach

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
open Xinghan.Joint.Gap (charge balanced)
open Xinghan.Joint.Feasibility (anchor passes)
variable {M N : V → V → Int}

theorem trim (m : sheet G v Y fs) (d : insideList Y fs D) (r : routes fs Y D T) :
    ∃ M, routes fs Y D M ∧ contained D M T ∧ unbroken fs D M := by
  let B (i : Int) := ∃ M, routes fs Y D M ∧ contained D M T ∧ size D M = i
  have h : ∀ i, B i → 0 ≤ i := by rintro _ ⟨M,_,_,rfl⟩; exact nonneg _ _
  obtain ⟨i,⟨M,t,s,u⟩,v₁⟩ := RouteCost.least B h
    (show B (size D T) from ⟨T,r,fun _ _ _ a => a,rfl⟩)
  refine ⟨M,t,s,(iff_minimal m d t).mpr ?_⟩
  intro N k a
  have l : contained D N T := fun _ _ e j => s _ _ e (a _ _ e j)
  exact (sizes a).2 (by rw [u]; exact v₁ _ ⟨N,k,l,rfl⟩)

theorem shrink (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : realized (cut G v) fs D T μ) (r : routes fs Y D M) (c : contained D M T) :
    realized (cut G v) fs D M μ := by
  obtain ⟨h,k,_⟩ := (Prescribe.exact m d).mp a
  exact (Prescribe.exact m d).mpr ⟨h,fun _ _ i t => k _ _ i (c _ _ i t),r⟩

theorem holds (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : routes fs Y D T) (s : routes fs Y D M) (h : contained D M T)
    (t : passes Y fs D T i₁) : passes Y fs D M i₁ := by
  obtain ⟨μ,p,c⟩ := (Feasibility.position m d).mpr ⟨r,t⟩
  exact ((Feasibility.position m d).mp ⟨μ,p,shrink m d c s h⟩).2

theorem connected (m : Completion.scene G s v Y fs) (d : insideList Y fs D)
    (r : unbroken fs D T) (p : region fs A)
    (u : ∀ x y, (x,y) ∈ D → T x y % 2 = 0 → (A x y ↔ A y x))
    (i : (x,y) ∈ fs.flatMap sides) (h : A x y) (j : (a,b) ∈ fs.flatMap sides) :
    A a b := SingleFrame.spread m d (r _ p u) p i h j

end Xinghan.Joint.Detach
