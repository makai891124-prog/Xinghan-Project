import FourteenShortDetourHalf

/-! 正面上的另两条边逐条绕开，每半程费用至多一。故整条替代路费用至多二，原先要求至少三的单边扩大无法触发。 -/

namespace Xinghan.Joint.ShortDetour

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

theorem leg (m : sheet G v Y fs) (a : narrow (cut G v) fs W)
    (f : CyclicFace fs z x y) (u : 0 ≤ W x y)
    (e : avoids i j y x) (k : ∀ w, w ≠ z → avoids i j y w ∧ avoids i j w x) :
    ∃ n, trip (off (cut G v) i j) (fee W) Y y x n ∧ n ≤ 1 := by
  have t := (tri_edges m.shortest.1.1 f).2.1
  by_cases h : W x y = 1
  · exact half m a f h k
  have b := (a.bound _ _ t).2
  have l := a.rev _ _ t
  exact ⟨_,one_step ((cut G v).symm t) e W _,by unfold fee; omega⟩

theorem around (m : sheet G v Y fs) (a : narrow (cut G v) fs W)
    (f : CyclicFace fs x y z) (p : row W (x,y,z) = 2) :
    bypass (cut G v) Y W x y := by
  obtain ⟨i,j,k⟩ := distinct m f
  obtain ⟨u,r,v₁⟩ := tri_edges m.shortest.1.1 f
  have m₁ := (a.bound _ _ u).2
  have m₂ := (a.bound _ _ r).2
  have m₃ := (a.bound _ _ v₁).2
  rw [row_at] at p
  obtain ⟨n,b,l⟩ := leg (i := x) (j := y) m a (rotate f) (by omega)
    (by unfold avoids; grind only) (by intro w h; unfold avoids; grind only)
  obtain ⟨o,c,t⟩ := leg (i := x) (j := y) m a f (by omega)
    (by unfold avoids; grind only) (by intro w h; unfold avoids; grind only)
  exact ⟨_,append b c,by omega⟩

theorem positive (m : sheet G v Y fs) (a : narrow (cut G v) fs W)
    (f : CyclicFace fs x y z) (e : W x y = 1) : row W (x,y,z) = 2 := by
  obtain ⟨_,r,t⟩ := tri_edges m.shortest.1.1 f
  have i := (a.bound _ _ r).1
  have j := (a.bound _ _ t).1
  have k := a.sum _ _ _ f
  unfold double at k
  rw [row_at]
  omega

theorem automatic (m : sheet G v Y fs) (a : narrow (cut G v) fs W)
    (i : inner fs x y) (e : W x y = 1) : bypass (cut G v) Y W x y := by
  obtain ⟨z,f⟩ := side_hit i.1
  exact around m a f (positive m a f e)

end Xinghan.Joint.ShortDetour
