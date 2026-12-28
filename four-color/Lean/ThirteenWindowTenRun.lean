import ThirteenNeighborResult

/-! 仅以十一帧为输入。序号 2、3 的信号直接取 C、B，序号 4 到 13 依次取 D。 -/

namespace Xinghan.Joint.WindowTen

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

open Xinghan.Joint.Views (copy_inside copy_keeps)
open Xinghan.Joint.Windows (film role stillD stillMask incompatible)
variable {n : Nat}

open Xinghan.Joint.Flights
open Xinghan.Joint.Fourteen (Signal Tail Line Read gap off weight)
variable {X : Nat → V → Color}

structure run (G : Graph V) (l : List V) (Y : Seat → V) (X : Nat → V → Color) : Prop where
  table : Supports G l
  good : ∀ t ≤ 10, Boundary.Proper G.edge (X t)
  rim : ∀ t ≤ 6, ∀ j, X t (Y j) = tones (Shadow.raw (role t j))
  rule : ∀ i ∈ l, ∀ t < 10, (X (t+1) i = tones .B ↔ X t i = tones .D) ∧
    (X (t+1) i = tones .C ↔ X t i = tones .B)

def same (X : Nat → V → Color) (l : List V) (i j : Nat) :=
  ∀ u ∈ l, mask (X i) u = mask (X j) u

def bits (X : Nat → V → Color) (x : V) : Signal
  | 0 | 1 => False
  | 2 => X 0 x = tones .C
  | 3 => X 0 x = tones .B
  | t+4 => X t x = tones .D

variable {t : Nat}

theorem run.readB (h : run G l Y X) (m : i ∈ l) (k : t ≤ 10) :
    bits X i (t+3) ↔ X t i = tones .B := by
  cases t with
  | zero => rfl
  | succ n =>
    change X n i = tones .D ↔ _
    exact (h.rule i m n (by omega)).1.symm

theorem run.readC (h : run G l Y X) (m : i ∈ l) (k : t ≤ 10) :
    bits X i (t+2) ↔ X t i = tones .C := by
  cases t with
  | zero => rfl
  | succ n =>
    change bits X i (n+3) ↔ _
    exact (h.readB m (show n ≤ 10 by omega)).trans (h.rule i m n (by omega)).2.symm

theorem run.three (h : run G l Y X) (m : i ∈ l) (k : t ≤ 10) :
    gap (bits X i (t+2)) (bits X i (t+3)) (bits X i (t+4)) ∧
    (off (bits X i (t+2)) (bits X i (t+3)) (bits X i (t+4)) ↔ X t i = tones .A) ∧
    (bits X i (t+2) ∨ bits X i (t+3) ↔ mask (X t) i = true) := by
  rw [h.readB m k,h.readC m k]
  exact Windows.alone _

end Xinghan.Joint.WindowTen
