import FourteenEnlargeTotal

/-! 先用一份原实现统一校准新面场。此后原来的每一种非负圈边读数都能在这同一份新面场中保留。 -/

namespace Xinghan.Joint.Enlarge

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
open Xinghan.Joint.Detach (unbroken contained size)
variable {P₂ : V → V → Int}
open Xinghan.Joint.SignCount (exterior)

def supports (G : Graph V) (Y : Seat → V) (fs : List (Face V))
    (P R : V → V → Int) :=
  ∃ W, narrow G fs W ∧ (∀ f ∈ fs, row W f = charge P f) ∧
    ∀ x y, (x,y) ∈ border Y → W x y = R x y

def positive (Y : Seat → V) (R : V → V → Int) :=
  ∀ x y, (x,y) ∈ border Y → 0 ≤ R x y

theorem align (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : reads fs D T P) (l : contained D M T) (v₁ : routes fs Y D M)
    (k : normal fs (charge P)) (b : positive Y R) (w : supports (cut G v) Y fs P R) :
    ∃ P₂, reads fs D M P₂ ∧ normal fs (charge P₂) := by
  obtain ⟨P₂,t⟩ := (ParityMarks.exact m d).mp v₁
  obtain ⟨W,a,h,s⟩ := w
  obtain ⟨U,u,j,f⟩ := move m d r t l a h
  have e : positive Y W := fun _ _ i => (s _ _ i).symm ▸ b _ _ i
  have z := interval (E:=border Y) (W:=W) (U:=U) (fun _ _ i => bounds m u e f i)
  have y₁ := (boundary m a h).symm.trans k.2
  have z₁ := SquareStep.odd_total m u
  have g := boundary m u j
  by_cases q : total (border Y) U = 2
  · exact ⟨P₂,t,fun f _ => Gap.values _ f,g.trans q⟩
  refine ⟨_,SingleFrame.opposite t,fun f _ => Gap.values _ f,?_⟩
  rw [negative,g]
  omega

theorem preserve (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : reads fs D T P) (t : reads fs D M P₂) (l : contained D M T)
    (k : normal fs (charge P)) (k₂ : normal fs (charge P₂))
    (b : positive Y R) (a : narrow (cut G v) fs W)
    (h : ∀ f ∈ fs, row W f = charge P f) (s : ∀ x y, (x,y) ∈ border Y → W x y = R x y) :
    ∃ U, narrow (cut G v) fs U ∧ (∀ f ∈ fs, row U f = charge P₂ f) ∧
      (∀ x y, (x,y) ∈ border Y → U x y = R x y) ∧
      ∀ x y, (cut G v).edge x y → (U x y = 0 ↔ W x y = 0) := by
  obtain ⟨U,u,j,f⟩ := move m d r t l a h
  have e : positive Y W := fun _ _ i => (s _ _ i).symm ▸ b _ _ i
  have z := interval (E:=border Y) (W:=W) (U:=U) (fun _ _ i => bounds m u e f i)
  have y₁ := (boundary m a h).symm.trans k.2
  have y₂ := (boundary m u j).symm.trans k₂.2
  exact ⟨U,u,j,fun _ _ i => (z.2.2 (y₂.trans y₁.symm) _ _ i).trans (s _ _ i),f⟩

end Xinghan.Joint.Enlarge
