import ThirteenFlightsHop

/-! 跟随转动的起读位置，同时保留原五个物理点。角色坐标每步向前两席。 -/

namespace Xinghan.Joint.Flights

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

def spin (Y : Seat → V) : Nat → Seat → V
  | 0 => Y
  | n+1 => roll (spin Y n)

theorem identifies (Y : Seat → V) (t : Nat) (j : Seat) :
    spin Y t (role t j) = Y j := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [spin,role,roll,pos]
    have h (k : Seat) : Shadow.atSeat .s (Shadow.atSeat k .r) = k := by cases k <;> rfl
    rw [h]
    exact ih

theorem spin_cycle (Y : Seat → V) : spin Y 5 = Y := by
  funext j
  cases j <;> rfl

theorem spin_plus (Y : Seat → V) (m n : Nat) : spin Y (m+n) = spin (spin Y m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,spin,spin,ih]

noncomputable def fly (G : Graph V) (v : V) (l : List V) (Y : Seat → V) (α : V → Color) :
    Nat → V → Color
  | 0 => α
  | n+1 => hop G v l (spin Y n) (fly G v l Y α n)

theorem at_time (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (n : Nat) :
    Panel G v (spin Y n) l tones (fly G v l Y α n) := by
  induction n with
  | zero => exact p
  | succ n ih => exact new_panel ih bad

theorem fly_fixed (G : Graph V) (v : V) (Y : Seat → V) (α : V → Color) (m : i ∉ l) (n : Nat) :
    fly G v l Y α n i = α i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fly,outside _ _ _ _ m,ih]

end Xinghan.Joint.Flights
