import ThirteenViewsResult
import ThirteenFourteenTriangle

/-! 同一张图上的十五帧。只在支撑内要求 B、C 的传递规律。第十四帧以后的值不参与任何条件。 -/

namespace Xinghan.Joint.Windows

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate scene)
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.Shadow (Ink Seat Chart)
open Xinghan.Fixed (pos lanePin Good Wheel)
open Xinghan.BitFiber
open Xinghan.Flux (Surface)
variable {Y Z : Seat → V} {α β γ δ η θ ι : V → Color} {ts : List (Face V)} {o : Seat}
open Xinghan.Joint.Relay
open Xinghan.Joint.Completion (real_difference differ)
variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {bad : ¬DoubleUse G v}

open Xinghan.Joint.Fourteen (Signal Clip Side gap off weight)
variable {X : Nat → V → Color}

def role : Nat → Seat → Seat
  | 0, j => j
  | t+1, j => Shadow.atSeat (role t j) .r

def dAt (X : Nat → V → Color) (x : V) : Signal := fun t => X t x = tones .D

structure film (G : Graph V) (l : List V) (Y : Seat → V) (X : Nat → V → Color) : Prop where
  table : Supports G l
  good : ∀ t ≤ 14, Boundary.Proper G.edge (X t)
  rim : ∀ t ≤ 10, ∀ j, X t (Y j) = tones (Shadow.raw (role t j))
  rule : ∀ i ∈ l, ∀ t < 14, (X (t+1) i = tones .B ↔ X t i = tones .D) ∧
    (X (t+1) i = tones .C ↔ X t i = tones .B)

/-- 第一个十步窗口只比较 D，第二个只比较 AD／BC。 -/
def stillD (X : Nat → V → Color) (l : List V) :=
  ∀ i ∈ l, (X 0 i = tones .D ↔ X 10 i = tones .D)
def stillMask (X : Nat → V → Color) (l : List V) :=
  ∀ i ∈ l, mask (X 4) i = mask (X 14) i

theorem alone (a : Color) :
    gap (a = tones .C) (a = tones .B) (a = tones .D) ∧
    (off (a = tones .C) (a = tones .B) (a = tones .D) ↔ a = tones .A) ∧
    (a = tones .C ∨ a = tones .B ↔ a.1 = true) := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> simp [gap,off,tones]

theorem film.reading (f : film G l Y X) (m : i ∈ l) (t : Nat) (k : t ≤ 12) :
    (dAt X i t ↔ X (t+2) i = tones .C) ∧ (dAt X i (t+1) ↔ X (t+2) i = tones .B) :=
  ⟨((f.rule i m (t+1) (by omega)).2.trans (f.rule i m t (by omega)).1).symm,
    (f.rule i m (t+1) (by omega)).1.symm⟩

end Xinghan.Joint.Windows
