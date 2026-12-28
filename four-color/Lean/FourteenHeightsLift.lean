import FourteenTwoTrailsResult

/-! 给定面和后，任一重填都与旧边场相差一份真正的整数梯度。 -/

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

def sameFaces (fs : List (Face V)) (W U : V → V → Int) :=
  ∀ f ∈ fs, row W f = row U f

def sameRim (Y : Seat → V) (p q : V → Int) :=
  ∀ i, p (Y i) % 4 = q (Y i) % 4

def slope (G : Graph V) (W : V → V → Int) (h : V → Int) :=
  ∀ x y, G.edge x y → h y - h x ≤ 1 - W x y

def move (p h : V → Int) (x : V) := p x + h x

def arrow (G : Graph V) (W : V → V → Int) (x y : V) := G.edge x y ∧ W x y = 1

theorem integrate (d : exact_table G fs) (a : narrow G fs W) (b : narrow G fs U)
    (c : sameFaces fs W U) :
    ∃ h : V → Int, ∀ x y, G.edge x y → U x y - W x y = h y - h x := by
  have l : skew G 0 (fun x y => U x y - W x y) := by
    intro x y e
    simp only [Int.zero_dvd,a.rev _ _ e,b.rev _ _ e]
    omega
  have r : flat fs 0 (fun x y => U x y - W x y) := by
    intro x y z t
    simp only [Int.zero_dvd]
    rcases t with t|t|t <;> have v := c _ t <;> rw [row_at,row_at] at v <;> omega
  obtain ⟨h,k⟩ := d _ _ l r
  refine ⟨h,fun x y e => ?_⟩
  have i := k _ _ e
  simp only [Int.zero_dvd] at i
  omega

theorem on_steps (t : ∀ i, H₁ (Y i) = H₁ (Y (Shadow.next i))) (i : Seat) :
    H₁ (Y i) = H₁ (Y .p) := by
  have p := t .p
  have q := t .q
  have r := t .r
  have s := t .s
  simp only [Shadow.next] at p q r s
  cases i <;> grind only

theorem adjust (m : sheet G v Y fs) (a : narrow (cut G v) fs (centered p))
    (b : narrow (cut G v) fs (centered q)) (r : sameRim Y p q)
    (k : sameFaces fs (centered p) (centered q)) :
    ∃ h, slope (cut G v) (centered p) h ∧ (∀ i, h (Y i) = 0) ∧
      ∀ x y, (cut G v).edge x y → centered q x y - centered p x y = h y - h x := by
  obtain ⟨H,u⟩ := integrate (StripFlow.integral m) a b k
  have e (i : Seat) : H (Y i) = H (Y (Shadow.next i)) := by
    have j := u _ _ (m.wheel.edge i)
    have l := r i
    have n := r (Shadow.next i)
    unfold centered at j
    omega
  refine ⟨fun x => H x - H (Y .p),?_,fun i => by simp [on_steps e i],?_⟩
  · intro x y t
    have h := b.bound _ _ t
    have z := u _ _ t
    unfold small at h
    dsimp
    omega
  intro x y t
  rw [u _ _ t]
  dsimp
  omega

end Xinghan.Joint.Heights
