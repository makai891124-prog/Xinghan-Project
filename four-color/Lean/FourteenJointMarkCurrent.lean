import FourteenSignCountResult

/-! 两侧面和相等，恰好是原来的奇度流非零。这里的两份观测使用同一套颜色编号。 -/

namespace Xinghan.Joint.JointMark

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

theorem thirds (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (n : CyclicFace fs x y z) (f : CyclicFace fs y x w) (i : W x y = 0) :
    row W (x,y,z) = row W (y,x,w) ↔ W y z ≠ W y w := by
  have e := (tri_edges m.shortest.1.1 n).1
  have s := (entry m c n).1
  have t := (entry m c f).1
  have u := (entry m c (rotate n)).2.1
  have j := (entry m c (rotate (rotate n))).2.1
  have k := (entry m c (rotate f)).2.1
  have l := (entry m c (rotate (rotate f))).2.1
  rw [row_at] at s
  rw [row_at,c.rev _ _ e] at t
  rw [row_at,row_at,c.rev _ _ e,c.rev _ _ (tri_edges m.shortest.1.1 f).2.2]
  unfold double at s t
  unfold small at u j k l
  omega

theorem read_eq (g : V → Color) (y z w : V) :
    centered (label ∘ g) y z = centered (label ∘ g) y w ↔ g z = g w := by
  constructor
  · intro k
    have i : (label (g z) - label (g w)) % 4 = 0 := by
      simp only [centered,Function.comp_apply] at k
      omega
    have t := SquareStep.same_read.mpr i
    rwa [SquareStep.inverse,SquareStep.inverse] at t
  simp only [centered,Function.comp_apply]
  intro k
  rw [k]

theorem same (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (n : CyclicFace fs x y z) (f : CyclicFace fs y x w) :
    SignCount.spin fs (centered (label ∘ g)) x y = SignCount.spin fs (centered (label ∘ g)) y x ↔
      current fs g x y ≠ 0 := by
  have c := SquareStep.measure a m.shortest.1.1
  rw [side m n,side m f,live m a n f,← SquareStep.constructed a (tri_edges m.shortest.1.1 n).1]
  by_cases r : centered (label ∘ g) x y = 0
  · rw [thirds m c n f r,ne_eq,read_eq g,and_iff_right r]
  have t := saturated m c n f r
  have h := (entry m c n).1
  unfold double at h
  exact iff_of_false (by omega) (fun e => r e.1)

end Xinghan.Joint.JointMark
