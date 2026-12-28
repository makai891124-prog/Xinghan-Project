import ThirteenRootClockResult

/-! 将逐步还原色名的写法与五步后统一还原色名的写法对齐。先处理色名置换和起读位置。 -/

namespace Xinghan.Joint.Translate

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

open Xinghan.Joint.WindowTen (same run exchange first_ten)

open Xinghan.Fixed (Block move paletteAt turn run5 back5)
open Xinghan.Joint.Overlaps (returned along)
variable {ξ : Color → Color} {ρ : Ink → Color}

def recolor : Nat → Color → Color
  | 0 => id
  | n+1 => retag ∘ recolor n

theorem recolor_inj (n : Nat) : Function.Injective (recolor n) := by
  induction n with
  | zero => exact fun _ _ a => a
  | succ n ih => exact retag_inj.comp ih

theorem keeps (n : Nat) (j : Ink) : recolor n (paletteAt tones n j) = tones j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [recolor,paletteAt,Function.comp_apply,Function.comp_apply,ih,retag_ink]

theorem position (Y : Seat → V) (n : Nat) : Flights.spin Y n = pos Y (turn n) := by
  induction n with
  | zero =>
    funext i
    cases i <;> rfl
  | succ n ih =>
    rw [Flights.spin,turn,ih,Views.roll_pos]

theorem flip_named (f : Function.Injective ξ) (a b c : Color) :
    ξ (Kempe.flip a b c) = Kempe.flip (ξ a) (ξ b) (ξ c) := by
  simp only [Kempe.flip,f.eq_iff]
  split <;> first | rfl | (split <;> rfl)

end Xinghan.Joint.Translate
