import FourteenRimLockOpposite

/-! 一条边非零时，它所在面的符号已经确定。因此改变符号的面在共边以外的两条边上至少有一份读数为零。 -/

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

theorem entry (m : sheet G v Y fs) (c : narrow (cut G v) fs W) (n : CyclicFace fs x y z) :
    double (row W (x,y,z)) ∧ small (W x y) ∧
      (W x y = 0 ∨ row W (x,y,z) = 2 * W x y) := by
  obtain ⟨e,r,s⟩ := tri_edges m.shortest.1.1 n
  have k := c.sum _ _ _ n
  have i := c.bound _ _ e
  have j := c.bound _ _ r
  have l := c.bound _ _ s
  rw [row_at]
  unfold double small at *
  omega

theorem at_border (t : adjust Y fs W U a b) (e : (x,y) ∈ border Y) : W x y = U x y := by
  simp only [border,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t.1 .p
  · exact t.1 .q
  · exact t.1 .r
  · exact t.1 .s
  exact t.1 .t

theorem along_rim (c : narrow G fs W) (d : narrow G fs U) (s : Surface G.edge Y fs)
    (t : adjust Y fs W U a b) (e : Core.outer Y x y) : W x y = U x y := by
  rcases e with r|r
  · exact at_border t r
  have k : (y,x) ∈ fs.flatMap sides := by
    obtain ⟨_,l,h⟩ := s
    exact h.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ r))
  obtain ⟨z,f⟩ := side_hit k
  have h := (tri_edges s.1 f).1
  rw [c.rev _ _ h,d.rev _ _ h,at_border t r]

theorem one_zero (m : sheet G v Y fs) (c : narrow (cut G v) fs W)
    (d : narrow (cut G v) fs U) (t : adjust Y fs W U a b) (n : CyclicFace fs x y z)
    (k : changed W U x y z) (l : ¬on a b x y) : W x y = 0 ∨ U x y = 0 := by
  have p := (entry m c n).2.2
  have q := (entry m d n).2.2
  by_cases r : Core.outer Y x y
  · have v₁ := along_rim c d m.shortest.1 t r
    unfold changed at k
    omega
  obtain ⟨w,_,f⟩ := Core.opposite_third m.wheel m.shortest (rotate (rotate n)) r
  have g := rotate f
  have h := alone m t n g k l
  have i := (entry m c g).2.2
  have j := (entry m d g).2.2
  have e := (tri_edges m.shortest.1.1 n).1
  rw [c.rev _ _ e] at i
  rw [d.rev _ _ e] at j
  unfold changed at k
  omega

end Xinghan.Joint.RimLock
