import FourteenClustersMixed

/-! 无出口时，两块各自可动、彼此无混合贡献的边界变化恰好分掉整份边界读数。 -/

namespace Xinghan.Joint.Clusters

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
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {A B C : V → V → V → Prop}

theorem free.balanced_after (a : free Y fs σ A) (f : balanced Y fs σ) :
    balanced Y fs (flip σ A) := (permitted f a.same).mpr a.inside

theorem moves (d : silent fs σ (together A B)) (Y : Seat → V) :
    square (rim Y fs σ) (rim Y fs (flip σ A)) (rim Y fs (flip σ B))
      (rim Y fs (flip (flip σ A) B)) := by
  intro i
  unfold rim
  rw [flip_effect,independent d,flip_effect,flip_effect]
  omega

theorem antipodes (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (f : balanced Y fs σ) (a : free Y fs σ A) (b : free Y fs σ B)
    (d : silent fs σ (together A B)) :
    opposite (rim Y fs σ) (rim Y fs (flip (flip σ A) B)) ∧
      opposite (rim Y fs (flip σ A)) (rim Y fs (flip σ B)) :=
  antipodal (moves d Y) (single_zero m bad f) (single_zero m bad (a.balanced_after f))
    (single_zero m bad (b.balanced_after f))
    (single_zero m bad ((b.after d).balanced_after (a.balanced_after f))) a.changes b.changes

theorem complete (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (f : balanced Y fs σ) (a : free Y fs σ A) (b : free Y fs σ B)
    (d : silent fs σ (together A B)) (o : Seat) :
    rim Y fs σ o = (rim Y fs (part σ A) o + rim Y fs (part σ B) o) % 3 := by
  have t := (antipodes m bad f a b d).2 o
  unfold rim at *
  rw [flip_effect,flip_effect] at t
  unfold charge at *
  omega

theorem cannot_vanish (m : Completion.scene G s v Y fs) (f : balanced Y fs σ) :
    ∃ i, rim Y fs σ i ≠ 0 := by
  obtain ⟨g,h,r⟩ := to_color m f
  apply Classical.byContradiction
  intro no
  have t (i : Seat) := (zero m h r i).mp (Classical.byContradiction (fun u => no ⟨i,u⟩))
  have a : g (Y .p) = g (Y .r) := t .q
  have b : g (Y .r) = g (Y .t) := t .s
  exact h _ _ (m.wheel.edge .t) (a.trans b).symm

end Xinghan.Joint.Clusters
