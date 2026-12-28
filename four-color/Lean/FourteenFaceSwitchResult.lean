import FourteenFaceSwitchBuild

/-! 从任意一次成功的两面调整反推出一份高度。删去共边的每条绕路都必须负担这份高度差。 -/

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

theorem lift (m : sheet G v Y fs) (a : narrow (cut G v) fs W)
    (b : narrow (cut G v) fs U) (t : adjust Y fs W U x y) :
    ∃ p : V → Int, ∀ i j, (cut G v).edge i j → U i j = change W x y p i j := by
  let Z (i j : V) := U i j - W i j + 4 * unitEdge x y i j
  have u : skew (cut G v) 0 Z := by
    intro i j e
    have h := unit_skew x y i j
    unfold Z
    rw [Int.zero_dvd,b.rev _ _ e,a.rev _ _ e]
    omega
  have h : flat fs 0 Z := by
    intro i j k f
    unfold Z
    rw [Int.zero_dvd]
    rcases f with f|f|f <;> have e := t.2 _ f <;> rw [row_at,row_at,row_at] at e <;> omega
  obtain ⟨p,r⟩ := StripFlow.integral m _ _ u h
  refine ⟨p,fun i j e => ?_⟩
  have k := r i j e
  rw [Int.zero_dvd] at k
  unfold Z at k
  unfold change
  omega

theorem necessary (m : sheet G v Y fs) (a : narrow (cut G v) fs W) (i : inner fs x y)
    (t : possible (cut G v) Y fs W x y) :
    atLeast (off (cut G v) x y) (fee W) Y x y (over W x y) := by
  obtain ⟨U,b,r⟩ := t
  obtain ⟨p,k⟩ := lift m a b r
  have w (j : Seat) : p (Y j) = p (Y (Shadow.next j)) := by
    have q := k _ _ (m.wheel.edge j)
    rw [change,off_zero (edge_out m i j),← r.1] at q
    omega
  have d : accepts (off (cut G v) x y) (fee W) Y p := by
    refine ⟨?_,fun j l => (Heights.on_steps w j).trans (Heights.on_steps w l).symm⟩
    intro u z n
    have h := k _ _ n.1
    have j := (b.bound _ _ n.1).2
    rw [change,off_zero n.2] at h
    unfold fee
    omega
  have e := present m.shortest.1.1 i
  have j : x ≠ y := fun h => (cut G v).irr _ (h ▸ e)
  have l := (b.bound _ _ e).1
  rw [k _ _ e,change,hit_one j] at l
  intro n q
  have s := RouteCost.test d q
  unfold over
  omega

theorem criterion (m : sheet G v Y fs) (a : narrow (cut G v) fs W) (i : inner fs x y) :
    possible (cut G v) Y fs W x y ↔
      atLeast (off (cut G v) x y) (fee W) Y x y (over W x y) :=
  ⟨necessary m a i,sufficient m a i⟩

end Xinghan.Joint.FaceSwitch
