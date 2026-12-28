import ThirteenMassClockResult

/-! 一处公共邻点的一个分组值若足以固定整张分组，就记录这一事实。背景颜色无需一致。 -/

namespace Xinghan.Joint.GateClock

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

open Xinghan.Joint.RootClock (tape at_n root_ink mark stable)
open Xinghan.Joint.Overlaps (returned along)
variable {Z' : Nat → V → Color}

open Xinghan.Joint.Stitched (witness aligned force changed alike line_up)
variable {D₀ D₁ D₂ : List (V → Color)}

open Xinghan.Joint.MassClock (recurrent growth at_frame)
open Xinghan.Joint.Translate (advance gap_five)
variable {r : Bool}

structure gate (G : Graph V) (v : V) (Y : Seat → V) (l : List V) (i : V) (r : Bool) : Prop where
  left : (cut G v).edge (Y .p) i
  right : (cut G v).edge (Y .q) i
  fix : ∀ {δ η}, Panel G v Y l tones δ → Panel G v Y l tones η →
    mask δ i = r → mask η i = r → ∀ x ∈ l, mask δ x = mask η x

def locked (G : Graph V) (v : V) (Y : Seat → V) (l : List V) := ∃ i r, gate G v Y l i r

theorem gate.bit (h : gate G v Y l i r) (p : Panel G v Y l tones α)
    (bad : ¬DoubleUse G v) :
    mask (lap G v l Y α) i = !(mask α i) :=
  lap_bit p bad h.left h.right ⟨p.proper,fun _ _ => rfl⟩

theorem gate.after (h : gate G v Y l i r) (p : Panel G v Y l tones α)
    (bad : ¬DoubleUse G v) (k : mask α i ≠ r) : mask (lap G v l Y α) i = r := by
  rw [h.bit p bad]
  exact (Bool.eq_not_of_ne (Ne.symm k)).symm

theorem gate.gains (h : gate G v Y l i r) (p : Panel G v Y l tones α)
    (bad : ¬DoubleUse G v) (k : mask α i = r) :
    returned (fly G v l Y α) l 0 := by
  have t := h.bit (at_five p bad) bad
  rw [h.bit p bad,Bool.not_not,k] at t
  intro x m
  change mask α x = mask (fly G v l Y α (5+5)) x
  rw [more_steps]
  exact h.fix p (at_five (at_five p bad) bad) k t _ m

theorem gate.later (h : gate G v Y l i r) (p : Panel G v Y l tones α)
    (bad : ¬DoubleUse G v) (k : mask α i ≠ r) :
    returned (fly G v l Y α) l 5 := by
  rw [show 5 = 5+0 from rfl,advance,spin_cycle]
  exact h.gains (at_five p bad) bad (h.after p bad k)

end Xinghan.Joint.GateClock
