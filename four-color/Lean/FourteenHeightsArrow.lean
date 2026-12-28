import FourteenHeightsMove

/-! 高度沿满值箭头单调不增。一个点只要既能从圈上抵达又能回到圈上，在整个同面和族中就不能改变颜色。 -/

namespace Xinghan.Joint.Heights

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
open Xinghan.Joint.CommonEdge (compatible fromPanel)
open Xinghan.Joint.SquareStep (read same_read)
variable {q H₁ H₂ : V → Int} {R : V → V → Prop}

def incoming (Y : Seat → V) (R : V → V → Prop) (x : V) := ∃ i, path R (Y i) x

def outgoing (Y : Seat → V) (R : V → V → Prop) (x : V) := ∃ i, path R x (Y i)

def fixed (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (p : V → Int) (x : V) :=
  ∀ q, fiber G Y fs p q → q x % 4 = p x % 4

theorem append (a : path R x y) (b : path R y z) : path R x z := by
  induction b with
  | start => exact a
  | step _ t ih => exact .step ih t

theorem descends (b : slope G W H₁) (r : path (arrow G W) x y) : H₁ y ≤ H₁ x := by
  induction r with
  | start => exact Int.le_refl _
  | step _ t ih =>
    have j := b _ _ t.1
    rw [t.2] at j
    omega

theorem transport (u : ∀ x y, G.edge x y →
    centered q x y - centered p x y = H₁ y - H₁ x)
    (r : path R x y) (e : ∀ i j, R i j → G.edge i j) :
    (q y - p y - H₁ y) % 4 = (q x - p x - H₁ x) % 4 := by
  induction r with
  | start => rfl
  | step _ t ih =>
    have j := u _ _ (e _ _ t)
    unfold centered at j
    omega

theorem locked (m : sheet G v Y fs) (a : narrow (cut G v) fs (centered p))
    (i : incoming Y (arrow (cut G v) (centered p)) x)
    (j : outgoing Y (arrow (cut G v) (centered p)) x) : fixed (cut G v) Y fs p x := by
  obtain ⟨i,t⟩ := i
  obtain ⟨j,r⟩ := j
  rintro q ⟨b,h,k⟩
  obtain ⟨H,u,l,z⟩ := adjust m a (of_proper m.shortest.1.1 b) h k
  have s := descends u t
  have f := descends u r
  have w := transport z t (fun _ _ e => e.1)
  have e := h i
  rw [l] at s f w
  omega

end Xinghan.Joint.Heights
