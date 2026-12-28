import ThirteenFlightsSite

/-! 每五步都回到相同的物理起点。换色落在原合法行集合上，公共邻点的第一位必翻转。 -/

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

noncomputable def lap (G : Graph V) (v : V) (l : List V) (Y : Seat → V) (α : V → Color) :=
  fly G v l Y α 5

theorem at_five (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) :
    Panel G v Y l tones (lap G v l Y α) := by
  have h := at_time p bad 5
  rw [spin_cycle] at h
  exact h

theorem lap_legal (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (m : p.legal β) :
    p.legal (lap G v l Y β) := by
  have t := at_five (Completion.other_panel p m) bad
  refine ⟨t.proper,?_⟩
  intro i h
  rcases h with k|⟨o,rfl⟩
  · rw [lap,fly_fixed _ _ _ _ k]
    exact m.2 _ (.inl k)
  exact fixed_chart t p o

theorem lap_inj (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (m : p.legal β)
    (k : p.legal γ) (e : lap G v l Y β = lap G v l Y γ) : β = γ :=
  fly_inj (Completion.other_panel p m) (Completion.other_panel p k) bad 5 e

theorem lap_bit (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (u : (cut G v).edge (Y .p) i) (w : (cut G v).edge (Y .q) i) (m : p.legal β) :
    mask (lap G v l Y β) i = !(mask β i) :=
  shift_site (make_film (Completion.other_panel p m) bad) u w

theorem more_steps (G : Graph V) (v : V) (l : List V) (Y : Seat → V)
    (α : V → Color) (n : Nat) :
    fly G v l Y α (5+n) = fly G v l Y (lap G v l Y α) n := by
  rw [fly_plus,spin_cycle,lap]

end Xinghan.Joint.Flights
