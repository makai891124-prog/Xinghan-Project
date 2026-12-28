import ThirteenTranslateLink

/-! 逐步改名与整轮改名在支撑上相等，轮末在全图相等。 -/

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

theorem all_frames (w : Wheel G v Y) (full : Supports (cut G v) l) (α : V → Color)
    (n : Nat) : ∀ i ∈ l, recolor n (run5 G v Y tones α n i) = fly G v l Y α n i := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro i h
    rw [run5,fly,inside _ _ _ _ h,recolor,Function.comp_apply,position,step,Function.comp_apply]
    exact congrArg retag (move_comm (recolor_inj n) (keeps n) ih w full h (turn n))

theorem send_lap (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (m : p.legal β) :
    p.send β = lap G v l Y β := by
  have q := Completion.other_panel p m
  funext i
  rw [Panel.send,back5,lap]
  by_cases e : i ∈ l
  · have r := Fixed.role5_spec p.wheel m.1 q.chart (p.stuck bad m.1 m.2) 5 (Nat.le_refl 5) i
    rw [ite_eq_left e,← all_frames p.wheel p.finite β 5 i e,← r,keeps]
  rw [ite_eq_right e,fly_fixed _ _ _ _ e]

end Xinghan.Joint.Translate
