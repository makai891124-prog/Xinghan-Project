import FourteenPortReachPath

/-! 能接收一个输入的圈边，恰好是余量通路可以抵达的那些圈边。任选一份相容的边表，读出的区域都相同。 -/

namespace Xinghan.Joint.PortReach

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
open Xinghan.Joint.CommonEdge
variable {z₁ z₂ : Edge V}

theorem common (m : sheet G v Y fs) (d : insideList Y fs D)
    (c : compatible (cut G v) Y fs Q W) (b : compatible (cut G v) Y fs Q U)
    (e : (x,y) ∈ fs.flatMap sides) :
    reached Y fs D W x y ↔ reached Y fs D U x y := by
  have i := least m d c
  have j := least m d b
  exact ⟨fun t => i.2 _ _ e t _ j.1,fun t => j.2 _ _ e t _ i.1⟩

theorem partner (a : pays Y fs D Q .r .t) (i : Seat) :
    active Y fs D Q i ↔ ∃ j, i ≠ j ∧ pays Y fs D Q i j := by
  constructor
  · intro k
    by_cases b : i = .r
    · subst i
      exact ⟨.t,by simp,a⟩
    by_cases u : i = .t
    · subst i
      exact ⟨.r,by simp,PortPairs.symm a⟩
    by_cases h : pays Y fs D Q i .r
    · exact ⟨.r,b,h⟩
    refine ⟨.t,u,?_⟩
    apply Classical.byContradiction
    intro r
    exact PortPairs.trans (limited a) (present a) k (present (PortPairs.symm a))
      (fun e => h (PortPairs.symm e)) r a
  rintro ⟨_,_,l⟩
  exact present l

theorem available_at (m : sheet G v Y fs) (d : insideList Y fs D)
    (c : compatible (cut G v) Y fs Q W) (i : Seat) :
    holds Y (reached Y fs D W) i ↔ ∃ j, i ≠ j ∧ pays Y fs D Q i j := by
  rw [trace d (least m d c)]
  exact partner (base m d c).2 i

theorem open_exit (m : sheet G v Y fs) (d : insideList Y fs D)
    (c : compatible (cut G v) Y fs Q W)
    (r : holds Y (reached Y fs D W) .s ∨
      (holds Y (reached Y fs D W) .p ∧ holds Y (reached Y fs D W) .q)) :
    Colorable G.edge := by
  obtain ⟨h,a⟩ := base m d c
  simp only [trace d (least m d c)] at r
  exact chain_exit m d h a r

end Xinghan.Joint.PortReach
