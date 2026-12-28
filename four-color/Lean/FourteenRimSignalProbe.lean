import FourteenRimSignalRead

/-! 取邻居和的两倍再加自己。五个单零读数化为一处同号、四处反号。 -/

namespace Xinghan.Joint.RimSignal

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

def probe (Q : Seat → Int) (i : Seat) := 2 * (Q (back i) + Q (next i)) + Q i
def mark (i : Seat) (k : Int) (j : Seat) := if i = j then k else 0

theorem circle (i j : Seat) :
    j = i ∨ j = next i ∨ j = next (next i) ∨ j = next (next (next i)) ∨
      j = next (next (next (next i))) := by
  have t := (Shadow.redo i j).symm
  cases u : Shadow.atSeat (Shadow.back i) j <;> rw [u] at t <;> simp only [atSeat] at t <;> grind only

theorem wave.probe_value (w : wave Q o k) (j : Seat) :
    probe Q j % 3 = (2 * mark o k j - k) % 3 := by
  have a := w.zero
  have b := w.one
  have c := w.two
  have d := w.three
  have e := w.four
  have ne (i : Seat) (h : Q i ≠ 0) : o ≠ i := by rintro rfl; exact h a
  have t := w.unit
  unfold signed at t
  rcases circle o j with rfl|rfl|rfl|rfl|rfl
  · unfold probe
    rw [show back j = next (next (next (next j))) from rfl,mark,ite_eq_left rfl]
    omega
  · rw [probe,back_next,mark,ite_eq_right (ne _ (show Q (next o) ≠ 0 by omega))]
    omega
  · rw [probe,back_next,mark,ite_eq_right (ne _ (show Q (next (next o)) ≠ 0 by omega))]
    omega
  · rw [probe,back_next,mark,ite_eq_right (ne _ (show Q (next (next (next o))) ≠ 0 by omega))]
    omega
  rw [probe,back_next,mark,ite_eq_right (ne _ (show Q (next (next (next (next o)))) ≠ 0 by omega)),
    Shadow.cycle]
  omega

end Xinghan.Joint.RimSignal
