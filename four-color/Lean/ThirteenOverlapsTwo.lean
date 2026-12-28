import ThirteenOverlapsFirst

/-! 相隔两步的两个十步窗口不能同时恢复分组。只需第 0 至第 12 帧。 -/

namespace Xinghan.Joint.Overlaps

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

theorem two_apart (h : run G l Y X) (t : run G l Z (later X)) (r : RimLaw G.edge Z)
    (m : same X l 0 10) (k : same X l 2 12) : False := by
  apply t.obstruction r k
  · exact fun _ a => first_point h m a
  exact fun _ _ _ => first_face h m

theorem two_steps (f : film G l Y X) (r : RimLaw G.edge (Flights.spin Y 2))
    (m : same X l 0 10) (k : same X l 2 12) : False := by
  apply two_apart (first_ten f) _ r m k
  refine ⟨f.table,fun i e => f.good (2+i) (by omega),?_,?_⟩
  · intro t ht j
    have a : Flights.spin Y 2 j = Y (Shadow.atSeat .q j) := by cases j <;> rfl
    have act (n : Nat) : role (2+n) (Shadow.atSeat .q j) = role n j := by
      induction n with
      | zero => cases j <;> rfl
      | succ n ih => rw [Nat.add_succ,role,ih,role]
    rw [later,a,f.rim _ (by omega),act]
  intro i e n k
  rw [later,later,Nat.add_succ]
  exact f.rule i e (2+n) (by omega)

theorem one_step (f : film G l Y X) (r : RimLaw G.edge Y)
    (m : same X l 0 10) (k : same X l 1 11) : False := by
  obtain ⟨i,a,_,b⟩ := WindowTen.film_flip f r m
  have link (n : Nat) (u : n < 14) :
      mask (X (n+1)) i = true ↔ X n i = tones .B ∨ X n i = tones .D := by
    have v := (Windows.alone (X (n+1) i)).2.2.symm
    rw [(f.rule i a n u).1,(f.rule i a n u).2] at v
    exact v
  have cur : mask (X 1) i = true ↔ X 0 i = tones .B ∨ X 0 i = tones .D :=
    link 0 (by omega)
  have aft : mask (X 11) i = true ↔ X 10 i = tones .B ∨ X 10 i = tones .D :=
    link 10 (by omega)
  rw [k i a,aft] at cur
  rcases b with b|b <;> simp [b.1,b.2,tones] at cur

end Xinghan.Joint.Overlaps
