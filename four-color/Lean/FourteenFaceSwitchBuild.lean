import FourteenFaceSwitchRule

/-! 所有绕路费用都达到阈值时，以截断最短费用改写原表。共边恰落在负一，其他边也不超界。 -/

namespace Xinghan.Joint.FaceSwitch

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
open Xinghan.Joint.SquareStep (small double narrow centered)
open Xinghan.Joint.Heights (sameFaces move)
variable {R : V → V → Prop} {H₁ H₂ : V → Int} {q : V → Int}
open Xinghan.Joint.RouteCost (accepts atLeast trip)
variable {f : Face V}

theorem cost (a : narrow G fs W) : ∀ i j, off G x y i j → 0 ≤ fee W i j := by
  intro i j e
  have k := (a.bound _ _ e.1).2
  unfold fee
  omega

theorem short_bound (a : narrow G fs W) (e : G.edge x y) :
    2 ≤ over W x y ∧ over W x y ≤ 4 := by
  have k := a.bound _ _ e
  unfold small at k
  unfold over
  omega

theorem bounded_at (a : narrow G fs W) (e : G.edge x y)
    (h : accepts (off G x y) (fee W) Y p) (u : small (change W x y p x y))
    (l : G.edge i j) : small (change W x y p i j) := by
  by_cases k : avoids x y i j
  · have r := h.1 i j ⟨l,k⟩
    have s := h.1 j i ⟨G.symm l,k.2,k.1⟩
    unfold fee at r s
    rw [a.rev _ _ l] at s
    rw [change,off_zero k]
    unfold small
    omega
  have v := skew_change a x y p e
  unfold avoids at k
  unfold small at *
  grind only

theorem within (a : narrow G fs W) (e : G.edge x y)
    (h : accepts (off G x y) (fee W) Y p) (t : p y - p x = over W x y)
    (l : G.edge i j) : small (change W x y p i j) := by
  have u : change W x y p x y = -1 := by
    have n : x ≠ y := fun k => G.irr _ (k ▸ e)
    rw [change,hit_one n,t,over]
    omega
  exact bounded_at a e h (by rw [u]; unfold small; omega) l

theorem frame (a : narrow G fs W) (b : validFaces G fs)
    (l : ∀ i j, G.edge i j → small (change W x y p i j)) :
    narrow G fs (change W x y p) := by
  refine ⟨l,fun _ _ e => skew_change a _ _ _ e,?_⟩
  intro i j k f
  obtain ⟨r,s,t⟩ := tri_edges b f
  have h := a.sum _ _ _ f
  have q := row_change W x y p (i,j,k)
  rw [row_at,row_at] at q
  have u := l _ _ r
  have v := l _ _ s
  have w := l _ _ t
  unfold small at u v w
  unfold double at *
  omega

theorem sufficient (m : sheet G v Y fs) (a : narrow (cut G v) fs W) (i : inner fs x y)
    (t : atLeast (off (cut G v) x y) (fee W) Y x y (over W x y)) :
    possible (cut G v) Y fs W x y := by
  have e := present m.shortest.1.1 i
  have k := short_bound a e
  obtain ⟨p,b,u⟩ := (RouteCost.exact (cost a) (by omega)).mp t
  refine ⟨_,frame a m.shortest.1.1 (fun _ _ h => within a e b u h),?_,fun _ _ => row_change _ _ _ _ _⟩
  intro j
  rw [change,off_zero (edge_out m i j),b.2 (Shadow.next j) j]
  omega

end Xinghan.Joint.FaceSwitch
