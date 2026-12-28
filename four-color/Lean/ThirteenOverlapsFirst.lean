import ThirteenWindowTenResult

/-! 若第零帧没有 D 且第十帧没有 C，在分组不变的点上只剩两种可能。两者各不能在同一三角面上占两点。 -/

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

def later (X : Nat → V → Color) (t : Nat) := X (2+t)

theorem alternatives {a b : Color} (e : a.1 = b.1) :
    a = tones .D ∨ b = tones .C ∨ a = tones .A ∨ b = tones .B := by
  have f := Windows.alone a
  have g := Windows.alone b
  simp only [off,gap] at f g
  grind only

theorem cross_at_two (h : run G l Y X) (a : i ∈ l) :
    (later X 0 i = tones .C ↔ X 0 i = tones .D) ∧
    (later X 6 i = tones .D ↔ X 10 i = tones .C) :=
  ⟨(h.readC a (show 2 ≤ 10 by omega)).symm,h.readC a (show 10 ≤ 10 by omega)⟩

theorem first_point (h : run G l Y X) (k : same X l 0 10) (a : i ∈ l) :
    WindowTen.separate_site (later X) i := by
  obtain ⟨u,v⟩ := cross_at_two h a
  intro m
  have e := k i a
  rw [mask,mask,u.mp m.1,v.mp m.2] at e
  contradiction

theorem first_face (h : run G l Y X) (k : same X l 0 10)
    (a : G.edge x y) (b : G.edge y z) (c : G.edge z x) :
    WindowTen.meet_face (later X) x y z := by
  have X₁ (i : V) (m : i ∈ l) :
      later X 0 i = tones .C ∨ later X 6 i = tones .D ∨
        X 0 i = tones .A ∨ X 10 i = tones .B := by
    rw [(cross_at_two h m).1,(cross_at_two h m).2]
    exact alternatives (k i m)
  have pair {i j : V} (e : G.edge i j) :=
    And.intro (h.good 0 (by omega) i j e) (h.good 10 (by omega) i j e)
  have u := X₁ x (h.table.2 _ _ a).1
  have v := X₁ y (h.table.2 _ _ b).1
  have w := X₁ z (h.table.2 _ _ c).1
  have p := pair a
  have q := pair b
  have r := pair c
  unfold WindowTen.meet_face
  grind only

end Xinghan.Joint.Overlaps
