import FourteenSignCountSum

/-! 一次交换保持正正、负负相邻对各自的数目，允许任意整数权。 -/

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

theorem exterior (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (i : insideList Y fs D) : total (fs.flatMap sides) W = total (border Y) W := by
  rw [Surgery.perm_total i,total_append,total_append,Area.reversed]
  have p : total D (fun x y => W x y + W y x) = 0 := by
    rw [← total_zero D]
    apply total_on
    intro x y j
    obtain ⟨⟨z,r⟩,_⟩ := OddFlow.sidesOf i j
    rw [c.rev _ _ (tri_edges m.shortest.1.1 r).1]
    omega
  rw [total_add] at p
  omega

theorem both (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (i : insideList Y fs D) (e : inner fs a b)
    (t : adjust Y fs W U a b) (weight : Int → Int) :
    total D (mark fs U weight) = total D (mark fs W weight) := by
  have r := sum_change m c d (List.Subset.refl fs) weight
  have y₁ : total (border Y) W = total (border Y) U := total_on fun _ _ j => at_border t j
  rw [exterior m c i,exterior m d i,y₁,Int.sub_self,Int.mul_zero] at r
  have l : total (border Y) (part fs W U weight) = 0 := by
    rw [← total_zero (border Y)]
    apply total_on
    intro x y j
    have o : (x,y) ∈ fs.flatMap sides :=
      i.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ j))
    obtain ⟨z,n⟩ := side_hit o
    exact no_gain m n (rim m c d e t n (Or.inl j))
  have g : total D (fun x y => mark fs U weight x y - mark fs W weight x y) =
      total D (fun x y => part fs W U weight x y + part fs W U weight y x) := by
    apply total_on
    intro x y j
    obtain ⟨⟨z,n⟩,⟨w,f⟩⟩ := OddFlow.sidesOf i j
    exact edge_balance m c d e t n f
  rw [Surgery.perm_total i,total_append,total_append,Area.reversed,l] at r
  rw [total_add,total_sub] at g
  omega

noncomputable def tally (fs : List (Face V)) (D : List (Edge V))
    (W : V → V → Int) (k : Int) : Int :=
  total D (mark fs W fun i => if i = k then 1 else 0)

theorem conserved (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (i : insideList Y fs D) (e : inner fs a b)
    (t : adjust Y fs W U a b) :
    tally fs D U 2 = tally fs D W 2 ∧ tally fs D U (-2) = tally fs D W (-2) :=
  ⟨both m c d i e t _,both m c d i e t _⟩

end Xinghan.Joint.SignCount
