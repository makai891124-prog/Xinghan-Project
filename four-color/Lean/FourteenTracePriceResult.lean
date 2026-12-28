import FourteenTracePriceTwo

/-! 交换前每份实现都在同一条绕行上支付二。交换后每份实现沿这条绕行逐边写满。 -/

namespace Xinghan.Joint.TracePrice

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
open Xinghan.Joint.RimLock
variable {weight : Int → Int}
open Xinghan.Joint.SignCount
open Xinghan.Joint.OddFlow (current live)
open Xinghan.Joint.Heights (sameFaces)
variable {R : V → V → Prop} {p₂ : V → Int}

theorem filled (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (e : inner fs x y) (t : adjust Y fs W U x y)
    (r : route (off (cut G v) x y) Y x y D) :
    total D (fee W) = 2 ↔ ∀ a b, (a,b) ∈ D → U a b = 1 := by
  have i := two m c d e t r
  constructor
  · intro k a b j
    have h := each (D:=D) (W:=fee U) (fun _ _ s => FaceSwitch.cost d _ _ (every r s)) j
    have u := FaceSwitch.cost d _ _ (every r j)
    unfold fee at h u i k
    omega
  intro h
  have l : total D (fee U) = 0 := by
    rw [← total_zero D]
    apply total_on
    intro a b j
    rw [fee,h _ _ j,Int.sub_self]
  omega

theorem common (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (e : inner fs x y) (f : possible (cut G v) Y fs W x y) :
    ∃ D, route (off (cut G v) x y) Y x y D ∧ D ≠ [] ∧
      (∀ P, atStart (cut G v) Y fs W P → P x y = 1 ∧ total D (fee P) = 2) ∧
      (∀ U, narrow (cut G v) fs U → adjust Y fs W U x y →
        U x y = -1 ∧ ∀ a b, (a,b) ∈ D → U a b = 1) := by
  obtain ⟨D,r,k⟩ := exact_two m c e f
  refine ⟨D,r,?_,fun _ h => ?_,fun _ d t => ?_⟩
  · intro j
    simp [j,total] at k
  · have l := unchanged m c e f h r
    exact ⟨l.1,l.2.trans k⟩
  exact ⟨(ShortDetour.reverse m c d e t).2,(filled m c d e t r).mp k⟩

end Xinghan.Joint.TracePrice
