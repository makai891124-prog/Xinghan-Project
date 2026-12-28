import FourteenShortDetourAround

/-! 向外转账四单位的两面交换一旦成功，共边只能从正一变成负一。高度差必为二。 -/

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

theorem price (m : sheet G v Y fs) (b : narrow (cut G v) fs U)
    (t : FaceSwitch.adjust Y fs W U x y) (e : inner fs x y)
    (k : ∀ i j, (cut G v).edge i j → U i j = change W x y p i j) :
    accepts (off (cut G v) x y) (fee W) Y p := by
  have w (j : Seat) : p (Y j) = p (Y (Shadow.next j)) := by
    have q := k _ _ (m.wheel.edge j)
    rw [change,FaceSwitch.off_zero (FaceSwitch.edge_out m e j),← t.1] at q
    omega
  refine ⟨?_,fun i j => (Heights.on_steps w i).trans (Heights.on_steps w j).symm⟩
  intro u z n
  have h := k _ _ n.1
  have j := (b.bound _ _ n.1).2
  rw [change,FaceSwitch.off_zero n.2] at h
  unfold fee
  omega

theorem reverse (m : sheet G v Y fs) (a : narrow (cut G v) fs W)
    (b : narrow (cut G v) fs U) (e : inner fs x y)
    (t : FaceSwitch.adjust Y fs W U x y) : W x y = 1 ∧ U x y = -1 := by
  obtain ⟨z,f⟩ := side_hit e.1
  obtain ⟨w,r⟩ := side_hit e.2
  have i := (SwitchCharge.on_two m a b t f r).1
  obtain ⟨n,h,l⟩ := around m a f i
  obtain ⟨p,k⟩ := FaceSwitch.lift m a b t
  have s := RouteCost.test (price m b t e k) h
  have j := FaceSwitch.present m.shortest.1.1 e
  have u : x ≠ y := fun v₁ => (cut G v).irr _ (v₁ ▸ j)
  have q := k _ _ j
  rw [change,FaceSwitch.hit_one u] at q
  have g := (b.bound _ _ j).1
  have z₁ := (a.bound _ _ j).2
  omega

def cheaper (G : Graph V) (Y : Seat → V) (W : V → V → Int) (x y : V) :=
  ∃ n, trip (off G x y) (fee W) Y x y n ∧ n ≤ 1

theorem exact (m : sheet G v Y fs) (a : narrow (cut G v) fs W) (e : inner fs x y) :
    possible (cut G v) Y fs W x y ↔ W x y = 1 ∧ ¬cheaper (cut G v) Y W x y := by
  constructor
  · intro u
    have h := FaceSwitch.necessary m a e u
    obtain ⟨U,b,t⟩ := u
    have l := (reverse m a b e t).1
    refine ⟨l,?_⟩
    rintro ⟨n,r,k⟩
    have j := h n r
    unfold over at j
    omega
  rintro ⟨k,h⟩
  apply FaceSwitch.sufficient m a e
  intro n r
  have t : ¬n ≤ 1 := fun j => h ⟨_,r,j⟩
  unfold over
  omega

end Xinghan.Joint.ShortDetour
