import FourteenSignCountSpin

/-! 改号面沿非共边恰有一种状态和邻面同号。把这一次计数分给改号的一侧。 -/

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

theorem equal_side (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (n : CyclicFace fs x y z) (f : CyclicFace fs y x w)
    (k : changed W U x y z) (l : row W (y,x,w) = row U (y,x,w)) (i : U x y ≠ 0) :
    row W (x,y,z) = row W (y,x,w) := by
  have h := saturated m d n f i
  have r := (entry m c n).1
  have u := (entry m d n).1
  unfold double at r u
  unfold changed at k
  omega

theorem marked (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (n : CyclicFace fs x y z) (f : CyclicFace fs y x w)
    (i : W x y = 0 → row W (x,y,z) = row W (y,x,w)) :
    mark fs W weight x y = share fs W weight x y := by
  by_cases r : W x y = 0
  · unfold mark share
    rw [side m n,side m f,i r,ite_eq_left rfl,ite_eq_left r]
  rw [no_mark m c n f r]
  exact (ite_eq_right r).symm

theorem assign (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (e : inner fs a b) (t : adjust Y fs W U a b)
    (n : CyclicFace fs x y z) (f : CyclicFace fs y x w)
    (k : changed W U x y z) :
    mark fs U weight x y - mark fs W weight x y =
      part fs W U weight x y + part fs W U weight y x := by
  by_cases l : on a b x y
  · obtain ⟨s,r⟩ := non_zero m c d e t l
    have j := (tri_edges m.shortest.1.1 n).1
    have p : W y x ≠ 0 := by rw [c.rev _ _ j]; omega
    have q : U y x ≠ 0 := by rw [d.rev _ _ j]; omega
    rw [no_mark m d n f r,no_mark m c n f s]
    simp only [part,share,ite_eq_right s,ite_eq_right r,ite_eq_right p,ite_eq_right q,
      Int.sub_zero,ite_self,Int.add_zero]
  have r := RimLock.alone m t n f k l
  have s := unequal m c d t n k l
  have j := marked (weight:=weight) m c n f fun p =>
    equal_side m c d n f k r (fun q => s (p.trans q.symm))
  have k' : changed U W x y z := Ne.symm k
  have u := marked (weight:=weight) m d n f fun p =>
    equal_side m d c n f k' r.symm (fun q => s (q.trans p.symm))
  rw [j,u,no_gain m f r,Int.add_zero]
  unfold part
  rw [side m n,side m n,ite_eq_right (show row W (x,y,z) ≠ row U (x,y,z) from k)]

theorem edge_balance (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (e : inner fs a b) (t : adjust Y fs W U a b)
    (n : CyclicFace fs x y z) (f : CyclicFace fs y x w) :
    mark fs U weight x y - mark fs W weight x y =
      part fs W U weight x y + part fs W U weight y x := by
  by_cases k : row W (x,y,z) = row U (x,y,z)
  · by_cases l : row W (y,x,w) = row U (y,x,w)
    · rw [no_gain m n k,no_gain m f l]
      unfold mark
      rw [side m n,side m n,side m f,side m f,k,l]
      omega
    rw [reflected fs U,reflected fs W,Int.add_comm]
    exact assign m c d e t f n l
  exact assign m c d e t n f k

end Xinghan.Joint.SignCount
