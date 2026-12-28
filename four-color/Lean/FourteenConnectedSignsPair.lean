import FourteenEnlargeResult

/-! 只要一批面的边界全是标记，两个实际输入一定同时在里面，或者同时在外面。 -/

namespace Xinghan.Joint.ConnectedSigns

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
open Xinghan.Joint.Enlarge (marks dominates)

def sealed (D : List (Edge V)) (T : V → V → Int) (A : V → V → Prop) :=
  ∀ x y, (x,y) ∈ D → T x y % 2 = 0 → (A x y ↔ A y x)

theorem even (fs : List (Face V)) (P : V → V → Int) (A : V → V → Prop) :
    mass fs (charge P) A % 2 = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [mass_cons,hit,charge]
    split <;> omega

theorem together (m : sheet G v Y fs) (d : insideList Y fs D) (r : reads fs D T P)
    (a : region fs A) (h : sealed D T A)
    (u : narrow (cut G v) fs W) (s : ∀ f ∈ fs, row W f = charge P f)
    (k : ∀ x y, (x,y) ∈ border Y → W x y = bill Y i₁ i₂ x y) :
    (holds Y A i₁ ↔ holds Y A i₂) ∧
      mass fs (charge P) A = takes Y A i₁ + takes Y A i₂ := by
  have t := Feasibility.marks m d r u s
  have c : total D (send A W) = 0 := by
    rw [← total_zero D]
    apply total_on
    intro x y i
    by_cases e : T x y % 2 = 1
    · have j := t _ _ i e
      simp [Feasibility.erase] at j
      simp [send,j]
    simp [send,sign,hit,h _ _ i (by omega)]
  have g := FaceCuts.field a d k (fun _ _ i => u.rev _ _ (OddFlow.edgeOf m d i))
  have z : mass fs (row W) A = mass fs (charge P) A := by
    unfold mass
    apply congrArg List.sum
    apply List.map_congr_left
    intro f j
    rw [s _ j]
  rw [request,z,combined m.wheel,c] at g
  refine ⟨?_,by omega⟩
  have b := even fs P A
  rw [PortPairs.read,PortPairs.read] at g
  split at g <;> split at g <;> first | omega | grind only

theorem tied (m : sheet G v Y fs) (d : insideList Y fs D) (r : reads fs D T P)
    (k : normal fs (charge P)) (e : i₁ ≠ i₂) (t : pays Y fs D (charge P) i₁ i₂)
    (a : region fs A) (h : sealed D T A) : holds Y A i₁ ↔ holds Y A i₂ := by
  obtain ⟨W,u,l,s⟩ := PortPairs.realize m d k e t
  exact (together m d r a h u s l).1

end Xinghan.Joint.ConnectedSigns
