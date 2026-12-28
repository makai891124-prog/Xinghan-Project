import ThirteenWindowTenChange

/-! 第十帧外圈重新读作 ABACD。改变 C 判定的点在圈外，且确实由 B 换成 C 或由 C 换成 B。 -/

namespace Xinghan.Joint.WindowTen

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

def exchange (a b : Color) :=
  (a = tones .B ∧ b = tones .C) ∨ (a = tones .C ∧ b = tones .B)

theorem at_bc {a b : Color} (e : a.1 = b.1)
    (k : ¬ (a = tones .C ↔ b = tones .C)) : exchange a b := by
  have f := (Windows.alone a).2.2
  have g := (Windows.alone b).2.2
  unfold exchange
  grind only

theorem run.inside_flip (h : run G l Y X) (r : RimLaw G.edge Y) (m : same X l 0 10)
    (e : ∀ j, X 0 (Y j) = X 10 (Y j)) :
    ∃ i ∈ l, (∀ j, i ≠ Y j) ∧ exchange (X 0 i) (X 10 i) := by
  obtain ⟨i,a,k⟩ := h.changeC r m
  refine ⟨i,a,?_,at_bc (m i a) k⟩
  rintro j rfl
  exact k (by rw [e])

theorem first_ten (f : film G l Y X) : run G l Y X :=
  ⟨f.table,fun i a => f.good i (by omega),fun i a => f.rim i (by omega),
    fun x u i k => f.rule x u i (by omega)⟩

theorem film_flip (f : film G l Y X) (r : RimLaw G.edge Y) (m : same X l 0 10) :
    ∃ i ∈ l, (∀ j, i ≠ Y j) ∧ exchange (X 0 i) (X 10 i) := by
  refine (first_ten f).inside_flip r m ?_
  intro j
  rw [f.rim 0 (by omega),f.rim 10 (by omega)]
  cases j <;> rfl

end Xinghan.Joint.WindowTen
