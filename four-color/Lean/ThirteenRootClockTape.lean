import ThirteenOverlapsResult
import ThirteenOffsetCurl

/-! 两段十步从第 0 和第 4 帧开始。额外的标记读出第 3 到 4 帧以及第 13 到 14 帧的实际换根。 -/

namespace Xinghan.Joint.RootClock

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
open Xinghan.Joint.Fourteen (gap off)
variable {X : Nat → V → Color}

open Xinghan.Joint.WindowTen (same run exchange first_ten)

open Xinghan.Joint.Offset (Tape)

def tape (X : Nat → V → Color) (i : V) : Tape
  | 0 => X 0 i = tones .C
  | 1 => X 0 i = tones .B
  | t+2 => X t i = tones .D

theorem c_bit (f : film G l Y X) (a : i ∈ l) (n : Nat) (e : n ≤ 14) :
    tape X i n ↔ X n i = tones .C := by
  match n with
  | 0 => rfl
  | 1 => exact (f.rule _ a 0 (by omega)).2.symm
  | n+2 => exact (f.reading a n (by omega)).1

theorem b_bit (f : film G l Y X) (a : i ∈ l) (n : Nat) (e : n ≤ 14) :
    tape X i (n+1) ↔ X n i = tones .B := by
  cases n with
  | zero => rfl
  | succ n => exact (f.rule _ a n (by omega)).1.symm

theorem at_n (f : film G l Y X) (a : i ∈ l) (n : Nat) (e : n ≤ 14) :
    gap (tape X i n) (tape X i (n+1)) (tape X i (n+2)) ∧
    (off (tape X i n) (tape X i (n+1)) (tape X i (n+2)) ↔ X n i = tones .A) ∧
    (tape X i n ∨ tape X i (n+1) ↔ mask (X n) i = true) := by
  rw [c_bit f a n e,b_bit f a n e]
  exact Windows.alone _

def mark (a b : Color) :=
  (a = tones .A ∧ b = tones .A) ∨ (a = tones .C ∧ b = tones .D)

theorem root_ink (f : film G l Y X) (a : i ∈ l) (n : Nat) (e : n < 14) :
    Offset.root (tape X i n) (tape X i (n+1)) (tape X i (n+2)) (tape X i (n+3)) ↔
      mark (X n i) (X (n+1) i) := by
  have k := (at_n f a n (by omega)).2.1
  have m := (at_n f a (n+1) (by omega)).2.1
  rw [Offset.root,k,m,c_bit f a n (by omega)]
  rfl

end Xinghan.Joint.RootClock
