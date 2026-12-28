import FourteenShortDetourResult

/-! 共边以外的两张相邻面不可能同时变号。证明需要真实面表的反向第三点与原点不同。 -/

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

def changed (W U : V → V → Int) (x y z : V) := row W (x,y,z) ≠ row U (x,y,z)

def on (a b x y : V) := (x = a ∧ y = b) ∨ (y = a ∧ x = b)

theorem around (W : V → V → Int) (x y z : V) : row W (x,y,z) = row W (y,z,x) := by
  rw [row_at,row_at]
  omega

theorem shift (k : changed W U x y z) : changed W U y z x := by
  unfold changed at *
  rw [← around W x y z,← around U x y z]
  exact k

theorem change_eq (t : adjust Y fs W U a b) (n : CyclicFace fs x y z) :
    row U (x,y,z) = row W (x,y,z) - 4 * row (unitEdge a b) (x,y,z) := by
  rcases n with n|n|n <;> have k := t.2 _ n <;> simp only [row_at] at k ⊢ <;> omega

theorem touches (t : adjust Y fs W U a b) (n : CyclicFace fs x y z) (k : changed W U x y z) :
    on a b x y ∨ on a b y z ∨ on a b z x := by
  have h := change_eq t n
  rw [row_at (unitEdge a b)] at h
  unfold changed at k
  unfold on
  unfold unitEdge unitOf at h
  grind only

theorem no_border (m : sheet G v Y fs) (e : inner fs x y) : ¬Core.outer Y x y := by
  have u (i j : V) (k : (i,j) ∈ border Y) : (j,i) ∉ fs.flatMap sides := by
    simp only [border,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact FaceParity.absent m .p
    · exact FaceParity.absent m .q
    · exact FaceParity.absent m .r
    · exact FaceParity.absent m .s
    exact FaceParity.absent m .t
  exact fun h => h.elim (fun r => u _ _ r e.2) (fun r => u _ _ r e.1)

theorem different (m : sheet G v Y fs) (n : CyclicFace fs x y z) (f : CyclicFace fs y x w) :
    z ≠ w := by
  have k := no_border m (x := x) (y := y) ⟨CutPath.mem n,CutPath.mem f⟩
  obtain ⟨u,t,e⟩ := Core.opposite_third m.wheel m.shortest (rotate (rotate n)) k
  have i := Core.one_third m.wheel m.shortest e (rotate (rotate f))
  exact fun h => t (i.trans h.symm)

theorem alone (m : sheet G v Y fs) (t : adjust Y fs W U a b) (n : CyclicFace fs x y z)
    (f : CyclicFace fs y x w) (k : changed W U x y z) (l : ¬on a b x y) :
    row W (y,x,w) = row U (y,x,w) := by
  apply Classical.byContradiction
  intro j
  have u := touches t n k
  have v₁ := touches t f j
  have r := different m n f
  obtain ⟨p,q,s⟩ := ShortDetour.distinct m n
  obtain ⟨_,i,h⟩ := ShortDetour.distinct m f
  unfold on at *
  grind only

end Xinghan.Joint.RimLock
