import FourteenRimLockZero

/-! 一张变号面上的另外两条边各有一次零值和一次非零值，因而整张面不能含五圈边。 -/

namespace Xinghan.Joint.RimLock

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

theorem unequal (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (t : adjust Y fs W U a b) (n : CyclicFace fs x y z)
    (k : changed W U x y z) (l : ¬on a b x y) : W x y ≠ U x y := by
  intro e
  have h : W x y = 0 := (one_zero m c d t n k l).elim id (fun j => e.trans j)
  have r := entry m c n
  have u := entry m d n
  have p := (entry m c (rotate n)).2.1
  have q := (entry m c (rotate (rotate n))).2.1
  have i := (entry m d (rotate n)).2.1
  have j := (entry m d (rotate (rotate n))).2.1
  have w : W y z ≠ 0 ∧ W z x ≠ 0 ∧ U y z ≠ 0 ∧ U z x ≠ 0 := by
    have g := r.1
    have f := u.1
    rw [row_at] at g f
    unfold small at p q i j
    unfold double at g f
    omega
  have s : on a b y z := Classical.byContradiction fun b =>
    (one_zero m c d t (rotate n) (shift k) b).elim w.1 w.2.2.1
  have f : on a b z x := Classical.byContradiction fun b =>
    (one_zero m c d t (rotate (rotate n)) (shift (shift k)) b).elim w.2.1 w.2.2.2
  obtain ⟨v₁,v₂,v₃⟩ := ShortDetour.distinct m n
  unfold on at *
  grind only

theorem rim (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (e : inner fs a b)
    (t : adjust Y fs W U a b) (n : CyclicFace fs x y z) (l : Core.outer Y x y) :
    row W (x,y,z) = row U (x,y,z) := by
  have i := no_border m e
  have f : ¬on a b x y := by unfold on; unfold Core.outer at *; grind only
  exact Classical.byContradiction fun k =>
    unequal m c d t n k f (along_rim c d m.shortest.1 t l)

theorem non_zero (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (e : inner fs a b)
    (t : adjust Y fs W U a b) (f : on a b x y) :
    W x y ≠ 0 ∧ U x y ≠ 0 := by
  obtain ⟨u,v₁⟩ := ShortDetour.reverse m c d e t
  have i := FaceSwitch.present m.shortest.1.1 e
  have n := c.rev _ _ i
  have o := d.rev _ _ i
  unfold on at f
  grind only

end Xinghan.Joint.RimLock
