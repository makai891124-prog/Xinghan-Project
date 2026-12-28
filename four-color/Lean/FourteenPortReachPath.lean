import FourteenPortReachClosed

/-! 面内可以旋转，跨到另一面仅在这条有向边尚未取满时允许。由两个端口可达的面恰为最小索取区。 -/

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

def source (Y : Seat → V) (e : Edge V) := e = (Y .r,Y .s) ∨ e = (Y .t,Y .p)

inductive step (fs : List (Face V)) (D : List (Edge V)) (W : V → V → Int) :
    Edge V → Edge V → Prop where
  | around {x y z : V} (t : CyclicFace fs x y z) : step fs D W (x,y) (y,z)
  | swap {x y : V} (k : (x,y) ∈ D ∨ (y,x) ∈ D) (u : W x y ≠ 1) :
      step fs D W (x,y) (y,x)

def reached (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (W : V → V → Int) (x y : V) :=
  ∃ e, source Y e ∧ path (step fs D W) e (x,y)

theorem extend (r : reached Y fs D W x y) (t : step fs D W (x,y) (u,w)) :
    reached Y fs D W u w := by
  obtain ⟨e,h,b⟩ := r
  exact ⟨e,h,.step b t⟩

theorem read_region (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) (W : V → V → Int) :
    region fs (reached Y fs D W) := by
  intro x y z t
  exact ⟨fun r => extend r (.around t),
    fun r => extend (extend r (.around (rotate t))) (.around (rotate (rotate t)))⟩

theorem stable (f : region fs A) (b : closedAt D W A)
    (t : step fs D W z₁ z₂) (i : A z₁.1 z₁.2) : A z₂.1 z₂.2 := by
  cases t with
  | around t => exact (f _ _ _ t).mp i
  | swap k u => exact Classical.byContradiction fun n => u (b _ _ ⟨k,i,n⟩)

theorem least (m : sheet G v Y fs) (d : insideList Y fs D)
    (c : compatible (cut G v) Y fs Q W) : core fs D Q (reached Y fs D W) := by
  constructor
  · apply (characterization m d c (read_region _ _ _ _)).mpr
    refine ⟨⟨_,.inl rfl,.start⟩,⟨_,.inr rfl,.start⟩,?_⟩
    rintro x y ⟨k,h,l⟩
    exact Classical.byContradiction fun n => l (extend h (.swap k n))
  rintro x y _ ⟨e,k,h⟩ B t
  obtain ⟨i,j,u⟩ := (characterization m d c t.1).mp t
  have l {w : Edge V} (p : path (step fs D W) e w) : B w.1 w.2 := by
    induction p with
    | start =>
      rcases k with rfl|rfl
      · exact i
      exact j
    | step _ s ih => exact stable t.1 u s ih
  exact l h

end Xinghan.Joint.PortReach
