import FourteenRimLockResult

/-! 每对同号相邻面只记一次。把数目的改变先分给改号面上的零边。 -/

namespace Xinghan.Joint.SignCount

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

noncomputable def spin (fs : List (Face V)) (W : V → V → Int) (x y : V) : Int :=
  if h : ∃ z, CyclicFace fs x y z then row W (x,y,h.choose) else 0

theorem side (m : sheet G v Y fs) (n : CyclicFace fs x y z) (W : V → V → Int) :
    spin fs W x y = row W (x,y,z) := by
  have t : ∃ i, CyclicFace fs x y i := ⟨z,n⟩
  unfold spin
  rw [dite_eq_left t,Core.one_third m.wheel m.shortest (rotate (rotate t.choose_spec))
    (rotate (rotate n))]

noncomputable def mark (fs : List (Face V)) (W : V → V → Int)
    (weight : Int → Int) (x y : V) : Int :=
  if spin fs W x y = spin fs W y x then weight (spin fs W x y) else 0

theorem reflected (fs : List (Face V)) (W : V → V → Int) (weight : Int → Int)
    (x y : V) : mark fs W weight x y = mark fs W weight y x := by
  unfold mark
  split <;> split <;> grind only

noncomputable def share (fs : List (Face V)) (W : V → V → Int)
    (weight : Int → Int) (x y : V) : Int :=
  if W x y = 0 then weight (spin fs W x y) else 0

noncomputable def part (fs : List (Face V)) (W U : V → V → Int)
    (weight : Int → Int) (x y : V) : Int :=
  if spin fs W x y = spin fs U x y then 0
  else share fs U weight x y - share fs W weight x y

theorem no_gain (m : sheet G v Y fs) (n : CyclicFace fs x y z)
    (k : row W (x,y,z) = row U (x,y,z)) :
    part fs W U weight x y = 0 := by
  unfold part
  rw [side m n,side m n,k,ite_eq_left rfl]

theorem saturated (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (n : CyclicFace fs x y z) (f : CyclicFace fs y x w) (i : W x y ≠ 0) :
    row W (x,y,z) = -row W (y,x,w) := by
  have p := (entry m c n).2.2.resolve_left i
  have q := (entry m c f).2.2
  rw [c.rev _ _ (tri_edges m.shortest.1.1 n).1] at q
  omega

theorem no_mark (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (n : CyclicFace fs x y z) (f : CyclicFace fs y x w) (i : W x y ≠ 0) :
    mark fs W weight x y = 0 := by
  have h := saturated m c n f i
  have y₁ := (entry m c n).1
  unfold double at y₁
  unfold mark
  rw [side m n,side m f,ite_eq_right (by omega)]

end Xinghan.Joint.SignCount
