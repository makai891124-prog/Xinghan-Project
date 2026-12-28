import FourteenJointMarkCurrent

/-! 允许任意多次整图重填和相邻面交换。圈边所贴的面、两种同号对数分别不变。 -/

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

inductive chain (G : Graph V) (Y : Seat → V) (fs : List (Face V))
    (W : V → V → Int) : (V → V → Int) → Prop where
  | start : chain G Y fs W W
  | refill {P U : V → V → Int} (c : chain G Y fs W P)
      (h : Heights.sameFaces fs P U) : chain G Y fs W U
  | switch {P U : V → V → Int} {a b : V} (c : chain G Y fs W P)
      (r : narrow G fs P) (s : narrow G fs U)
      (e : inner fs a b) (t : adjust Y fs P U a b) : chain G Y fs W U

theorem along (h : Heights.sameFaces fs W U) (n : CyclicFace fs x y z) :
    row W (x,y,z) = row U (x,y,z) := by
  rcases n with n|n|n <;> have i := h _ n <;> simp only [row_at] at i ⊢ <;> omega

theorem frozen (m : sheet G v Y fs) (c : chain (cut G v) Y fs W U)
    (n : CyclicFace fs x y z) (l : Core.outer Y x y) : row W (x,y,z) = row U (x,y,z) := by
  induction c with
  | start => rfl
  | refill _ h ih => exact ih.trans (along h n)
  | switch _ r s e t ih => exact ih.trans (RimLock.rim m r s e t n l)

theorem fixed (m : sheet G v Y fs) (i : insideList Y fs D)
    (c : chain (cut G v) Y fs W U) (weight : Int → Int) :
    total D (mark fs U weight) = total D (mark fs W weight) := by
  induction c with
  | start => rfl
  | @refill P U _ h ih =>
    rw [← ih]
    apply total_on
    intro x y j
    obtain ⟨⟨z,n⟩,⟨w,f⟩⟩ := OddFlow.sidesOf i j
    unfold mark
    rw [side m n,side m n,side m f,side m f,along h n,along h f]
  | switch _ r s e t ih => exact (SignCount.both m r s i e t weight).trans ih

theorem invariant (m : sheet G v Y fs) (i : insideList Y fs D)
    (c : chain (cut G v) Y fs W U) :
    (∀ x y z, CyclicFace fs x y z → Core.outer Y x y → row W (x,y,z) = row U (x,y,z)) ∧
    tally fs D U 2 = tally fs D W 2 ∧ tally fs D U (-2) = tally fs D W (-2) :=
  ⟨fun _ _ _ n l => frozen m c n l,fixed m i c _,fixed m i c _⟩

end Xinghan.Joint.JointMark
