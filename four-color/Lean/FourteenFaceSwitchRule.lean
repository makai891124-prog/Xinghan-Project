import FourteenRouteCostResult

/-! 只动共边两侧的面和。把一侧减四、另一侧加四写到同一条有向边上，其余调整由整数高度负责。 -/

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

def inner (fs : List (Face V)) (x y : V) :=
  (x,y) ∈ fs.flatMap sides ∧ (y,x) ∈ fs.flatMap sides

def avoids (x y i j : V) := ¬(i = x ∧ j = y) ∧ ¬(j = x ∧ i = y)

def off (G : Graph V) (x y i j : V) := G.edge i j ∧ avoids x y i j

def fee (W : V → V → Int) (i j : V) := 1 - W i j

def over (W : V → V → Int) (x y : V) := 3 - W x y

def adjust (Y : Seat → V) (fs : List (Face V)) (W U : V → V → Int) (x y : V) :=
  (∀ i, W (Y i) (Y (Shadow.next i)) = U (Y i) (Y (Shadow.next i))) ∧
  ∀ f ∈ fs, row U f = row W f - 4 * row (unitEdge x y) f

def possible (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (W : V → V → Int) (x y : V) :=
  ∃ U, narrow G fs U ∧ adjust Y fs W U x y

noncomputable def change (W : V → V → Int) (x y : V) (p : V → Int) (i j : V) :=
  W i j + (p j - p i) - 4 * unitEdge x y i j

theorem off_zero (u : avoids x y i j) : unitEdge x y i j = 0 := by
  simp [unitEdge,unitOf,u.1,u.2]

theorem hit_one (e : x ≠ y) : unitEdge x y x y = 1 := by
  simp [unitEdge,unitOf,e]

theorem present (h : validFaces G fs) (a : inner fs x y) : G.edge x y := by
  obtain ⟨z,t⟩ := side_hit a.1
  exact (tri_edges h t).1

theorem edge_out (m : sheet G v Y fs) (k : inner fs x y)
    (i : Seat) : avoids x y (Y i) (Y (Shadow.next i)) := by
  have t := FaceParity.absent m i
  have l := k.1
  have r := k.2
  unfold avoids
  grind only

theorem skew_change (h : narrow G fs W) (x y : V) (p : V → Int) (e : G.edge i j) :
    change W x y p j i = -change W x y p i j := by
  have v := unit_skew x y i j
  have t := h.rev _ _ e
  unfold change
  omega

theorem row_change (W : V → V → Int) (x y : V) (p : V → Int) (f : Face V) :
    row (change W x y p) f = row W f - 4 * row (unitEdge x y) f := by
  obtain ⟨i,j,k⟩ := f
  rw [row_at,row_at,row_at]
  unfold change
  omega

end Xinghan.Joint.FaceSwitch
