import ThirteenFlightsFlight

/-! 取五圈前两席的同一公共邻点。五步后，它在 C、D 两色间交换。只用第零、二、三、五帧的相邻关系。 -/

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

theorem cd_of_clear {x : Color} (a : x ≠ tones .A) (b : x ≠ tones .B) :
    x = tones .C ∨ x = tones .D := by
  obtain ⟨x,y⟩ := x
  cases x <;> cases y <;> simp [tones] at *

theorem shift_site {X : Nat → V → Color} (f : film G l Y X)
    (e : G.edge (Y .p) i) (h : G.edge (Y .q) i) :
    mask (X 5) i = !(mask (X 0) i) := by
  have clear (t : Nat) (k : t ≤ 10) :
      X t i ≠ tones (Shadow.raw (role t .p)) ∧ X t i ≠ tones (Shadow.raw (role t .q)) := by
    rw [← f.rim t k .p,← f.rim t k .q]
    exact ⟨(f.good t (by omega) _ _ e).symm,(f.good t (by omega) _ _ h).symm⟩
  have g := (f.table.2 _ _ e).2
  have a := cd_of_clear (clear 0 (by omega)).1 (clear 0 (by omega)).2
  have b := cd_of_clear (clear 5 (by omega)).1 (clear 5 (by omega)).2
  have c : X 2 i ≠ tones .D ∧ X 2 i ≠ tones .A := clear 2 (by omega)
  have d : X 3 i ≠ tones .B ∧ X 3 i ≠ tones .A := clear 3 (by omega)
  have r : X 0 i = tones .D ↔ X 2 i = tones .C := (f.reading g 0 (by omega)).1
  have s : X 3 i = tones .C ↔ X 2 i = tones .B := (f.rule i g 2 (by omega)).2
  have u : X 3 i = tones .D ↔ X 5 i = tones .C := (f.reading g 3 (by omega)).1
  have bc : X 2 i = tones .B ∨ X 2 i = tones .C := by
    have v := Windows.alone (X 2 i)
    simp only [Fourteen.off,Fourteen.gap] at v
    grind only
  have cd := cd_of_clear d.2 d.1
  have cd' : tones .C ≠ tones .D := fun h => nomatch separate h
  have bc' : tones .B ≠ tones .C := fun h => nomatch separate h
  have t : (X 0 i = tones .C ∧ X 5 i = tones .D) ∨
      (X 0 i = tones .D ∧ X 5 i = tones .C) := by grind only
  rcases t with h|h <;> rw [mask,mask,h.1,h.2] <;> rfl

end Xinghan.Joint.Flights
