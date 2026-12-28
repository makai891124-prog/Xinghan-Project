import FourteenSquareStepDecode

/-! 从五席中任择一席。相邻两条圈边有读数，其余三条为零。回返一周迫使两个读数同号。 -/

namespace Xinghan.Joint.SquareStep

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

def port (i j : Seat) : Int := if j = i ∨ Shadow.next j = i then 1 else 0

def feeds (Y : Seat → V) (i : Seat) (W : V → V → Int) :=
  ∀ j, W (Y j) (Y (Shadow.next j)) = port i j

def pairOnly (Y : Seat → V) (i : Seat) (W : V → V → Int) :=
  ∀ j, W (Y j) (Y (Shadow.next j)) ≠ 0 ↔ j = i ∨ Shadow.next j = i

theorem two_ports (a : Proper (cut G v).edge g) (m : Fixed.Wheel G v Y)
    (k : ∀ j, first g (Y j) = true ↔ j = i₁) :
    pairOnly Y i₁ (centered (label ∘ g)) := by
  intro j
  rw [← pattern i₁ k j]
  exact not_congr (constructed a (m.edge _))

theorem odd_total (m : sheet G v Y fs) (a : narrow (cut G v) fs W) :
    total (border Y) W % 4 = 2 := by
  obtain ⟨p,_,u⟩ := decode m a
  have h (j : Seat) := u _ _ (m.wheel.edge j)
  have l := h .p
  have q := h .q
  have r := h .r
  have s := h .s
  have t := h .t
  simp only [Shadow.next,centered] at l q r s t
  simp [total,border,l,q,r,s,t]
  omega

theorem reads_at (Y : Seat → V) (i : Seat) (W : V → V → Int) : feeds Y i W ↔
     W (Y .p) (Y .q) = port i .p ∧ W (Y .q) (Y .r) = port i .q ∧
     W (Y .r) (Y .s) = port i .r ∧ W (Y .s) (Y .t) = port i .s ∧
     W (Y .t) (Y .p) = port i .t :=
    ⟨fun h => ⟨h .p,h .q,h .r,h .s,h .t⟩,fun ⟨a,b,c,d,e⟩ j => by
      cases j <;> first | exact a | exact b | exact c | exact d | exact e⟩

theorem same_sign (a : pairOnly Y i₁ W)
    (k : ∀ i, small (W (Y i) (Y (Shadow.next i)))) (e : total (border Y) W % 4 = 2) :
    feeds Y i₁ W ∨ feeds Y i₁ (fun x y => -W x y) := by
  have l (j : Seat) := And.intro (k j) (a j)
  have u := l .p
  have q := l .q
  have r := l .r
  have s := l .s
  have t := l .t
  simp [total,border] at e
  rw [reads_at,reads_at]
  cases i₁ <;> simp [small,Shadow.next,port] at u q r s t ⊢ <;> omega

end Xinghan.Joint.SquareStep
