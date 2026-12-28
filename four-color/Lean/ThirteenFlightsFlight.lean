import ThirteenFlightsSpin

/-! 截取任意十四步。支撑内在每一步实际重算 AC 连通块，支撑外不动。 -/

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

theorem fly_plus (G : Graph V) (v : V) (l : List V) (Y : Seat → V) (α : V → Color)
    (m n : Nat) :
    fly G v l Y α (m+n) = fly G v l (spin Y m) (fly G v l Y α m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,fly,fly,ih,spin_plus]

theorem fly_inj (p : Panel G v Y l tones α) (q : Panel G v Y l tones β)
    (bad : ¬DoubleUse G v) (t : Nat)
    (e : fly G v l Y α t = fly G v l Y β t) : α = β := by
  induction t with
  | zero => exact e
  | succ n ih => exact ih (hop_inj (at_time p bad n) (at_time q bad n) e)

theorem make_film (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) :
    film (cut G v) l Y (fly G v l Y α) := by
  refine ⟨p.finite,fun t _ => (at_time p bad t).proper,?_,?_⟩
  · intro t _ j
    have e := (at_time p bad t).chart.read (role t j)
    have pos0 (i : Seat) : Shadow.atSeat .p i = i := by cases i <;> rfl
    simp only [Function.comp_apply,pos0,identifies] at e
    exact e
  intro i m t _
  rw [fly,inside _ _ _ _ m]
  exact ⟨(one_record _ _ _ _ _).2.2,(one_record _ _ _ _ _).2.1⟩

theorem slice (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (n : Nat) :
    film (cut G v) l (spin Y n) (fun k => fly G v l Y α (n+k)) := by
  have e : (fun k => fly G v l Y α (n+k)) =
      fly G v l (spin Y n) (fly G v l Y α n) := funext fun k => fly_plus _ _ _ _ _ _ k
  rw [e]
  exact make_film (at_time p bad n) bad

end Xinghan.Joint.Flights
