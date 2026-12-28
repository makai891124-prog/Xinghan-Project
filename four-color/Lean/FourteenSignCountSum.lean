import FourteenSignCountAssign

/-! 每面恰有一条零边，沿该边记录整数权。把改变按面求和。 -/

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

theorem share_face (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (n : CyclicFace fs x y z) :
    row (share fs W weight) (x,y,z) = weight (row W (x,y,z)) := by
  have h := (entry m c n).1
  have i := (entry m c n).2.1
  have j := (entry m c (rotate n)).2.1
  have l := (entry m c (rotate (rotate n))).2.1
  have k (T : V → V → Int) (a b c : V) : row T (b,c,a) = row T (a,b,c) := by
    rw [row_at,row_at]
    omega
  rw [row_at]
  unfold share
  rw [side m n,side m (rotate n),side m (rotate (rotate n)),k W y z x,k W x y z]
  rw [row_at] at h
  unfold small at i j l
  unfold double at h
  split <;> split <;> split <;> omega

theorem face_change (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (n : CyclicFace fs x y z) :
    row (part fs W U weight) (x,y,z) = weight (row U (x,y,z)) - weight (row W (x,y,z)) := by
  by_cases k : row W (x,y,z) = row U (x,y,z)
  · have g : row W (y,z,x) = row U (y,z,x) := by simp only [row_at] at k ⊢; omega
    have j : row W (z,x,y) = row U (z,x,y) := by simp only [row_at] at k ⊢; omega
    rw [row_at,no_gain m n k,no_gain m (rotate n) g,no_gain m (rotate (rotate n)) j,k]
    omega
  have s : changed W U x y z := k
  have p {i j l : V} (t : CyclicFace fs i j l) (h : changed W U i j l) :
      part fs W U weight i j = share fs U weight i j - share fs W weight i j := by
    unfold part
    rw [side m t,side m t,ite_eq_right (show row W (i,j,l) ≠ row U (i,j,l) from h)]
  rw [← share_face (weight:=weight) m c n,← share_face (weight:=weight) m d n]
  simp only [row_at,p n s,p (rotate n) (shift s),p (rotate (rotate n)) (shift (shift s))]
  omega

theorem linear (h : double α) (i : double β) (weight : Int → Int) :
    4 * (weight α - weight β) = (weight 2 - weight (-2)) * (α - β) := by
  rcases h with h | h <;> rcases i with i | i <;> rw [h,i] <;> omega

theorem sum_change (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (s : ts ⊆ fs) (weight : Int → Int) :
    4 * total (ts.flatMap sides) (part fs W U weight) =
      (weight 2 - weight (-2)) * (total (ts.flatMap sides) U - total (ts.flatMap sides) W) := by
  induction ts with
  | nil => simp [total]
  | cons f ts ih =>
    obtain ⟨x,y,z⟩ := f
    have n : CyclicFace fs x y z := Or.inl (s List.mem_cons_self)
    have r := ih (fun _ i => s (List.mem_cons_of_mem _ i))
    have l := linear (entry m d n).1 (entry m c n).1 weight
    rw [← face_change m c d n] at l
    unfold row at l
    simp only [List.flatMap_cons,total_append]
    grind only

end Xinghan.Joint.SignCount
