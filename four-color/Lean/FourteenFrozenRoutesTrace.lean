import FourteenHeightsResult

/-! 一条 +1 迹从五圈出发并回到五圈，则它的每个端点，包括所有途中顶点，在同面和族中都钉住。 -/

namespace Xinghan.Joint.FrozenRoutes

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
open Xinghan.Joint.CommonEdge (compatible fromPanel)
open Xinghan.Joint.SquareStep (read same_read)
variable {q H₁ H₂ : V → Int} {R : V → V → Prop}
open Xinghan.Joint.Heights
open Xinghan.Joint.TwoTrails (trail pairing common secondStart firstEnd)

def follows (R : V → V → Prop) (E : List (Edge V)) :=
  ∀ i j, (i,j) ∈ E → R i j

theorem visit (t : trail x E y) (a : follows R E) : path R x y := by
  induction t with
  | zero => exact .start
  | go _ ih =>
    exact Heights.append (.step .start (a _ _ List.mem_cons_self))
      (ih (fun _ _ e => a _ _ (List.mem_cons_of_mem _ e)))

theorem midway (t : trail x E y) (a : follows R E) (e : (i,j) ∈ E) :
    path R x i ∧ path R j y := by
  induction t with
  | zero => exact (List.not_mem_nil e).elim
  | @go x z y E u ih =>
    have h : follows R E := fun _ _ s => a _ _ (List.mem_cons_of_mem _ s)
    rcases List.mem_cons.mp e with r|r
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
      exact ⟨.start,visit u h⟩
    have k := ih h r
    exact ⟨Heights.append (.step .start (a _ _ List.mem_cons_self)) k.1,k.2⟩

theorem freeze (m : sheet G v Y fs) (a : narrow (cut G v) fs (centered p))
    (t : trail (Y i₁) E (Y i₂)) (u : follows (arrow (cut G v) (centered p)) E)
    (e : (x,y) ∈ E) : fixed (cut G v) Y fs p x ∧ fixed (cut G v) Y fs p y := by
  have h := u _ _ e
  obtain ⟨i,j⟩ := midway t u e
  exact ⟨Heights.locked m a ⟨_,i⟩ ⟨_,Heights.append (.step .start h) j⟩,
    Heights.locked m a ⟨_,.step i h⟩ ⟨_,j⟩⟩

theorem rim_end (Y : Seat → V) (A : V → V → Prop) :
    (∃ i, secondStart Y A = Y i) ∧ (∃ j, firstEnd Y A = Y j) := by
  constructor
  · unfold secondStart
    split <;> exact ⟨_,rfl⟩
  unfold firstEnd
  split <;> exact ⟨_,rfl⟩

end Xinghan.Joint.FrozenRoutes
