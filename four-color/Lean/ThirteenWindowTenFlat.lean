import ThirteenWindowTenRun

/-! 十步后分组复原，推出延续律的顶点和边条件。 -/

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

theorem run.tail (h : run G l Y X) (k : same X l 0 10) (a : i ∈ l) : Tail (bits X i) := by
  constructor
  · intro n lo hi
    obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2,by omega⟩
    exact (h.three a (show t ≤ 10 by omega)).1
  have b := (h.three a (show 0 ≤ 10 by omega)).2.2
  have c := (h.three a (show 10 ≤ 10 by omega)).2.2
  rw [k i a] at b
  exact b.trans c.symm

theorem run.line (h : run G l Y X) (e : G.edge x y) : Line (bits X x) (bits X y) := by
  obtain ⟨a,b⟩ := h.table.2 _ _ e
  constructor
  · intro n lo hi
    obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2,by omega⟩
    intro p
    exact h.good t (by omega) _ _ e
      (((h.readC a (show t ≤ 10 by omega)).mp p.1).trans
        ((h.readC b (show t ≤ 10 by omega)).mp p.2).symm)
  intro n lo hi
  obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2,by omega⟩
  intro p
  exact h.good t (by omega) _ _ e
    (((h.three a (show t ≤ 10 by omega)).2.1.mp p.1).trans
      ((h.three b (show t ≤ 10 by omega)).2.1.mp p.2).symm)

def separate_site (X : Nat → V → Color) (x : V) :=
  ¬ (X 0 x = tones .C ∧ X 6 x = tones .D)

def meet_face (X : Nat → V → Color) (x y z : V) :=
  X 0 x = tones .C ∨ X 0 y = tones .C ∨ X 0 z = tones .C ∨
  X 6 x = tones .D ∨ X 6 y = tones .D ∨ X 6 z = tones .D

noncomputable def flux (X : Nat → V → Color) (x y : V) :=
  weight (Fourteen.read (bits X x)) (Fourteen.read (bits X y))

theorem run.flat (h : run G l Y X) (k : same X l 0 10)
    (u : G.edge x y) (v : G.edge y z) (w : G.edge z x)
    (a : separate_site X x) (b : separate_site X y) (c : separate_site X z)
    (t : meet_face X x y z) : flux X x y + flux X y z + flux X z x = 0 := by
  have i := h.tail k (h.table.2 _ _ u).1
  have j := h.tail k (h.table.2 _ _ v).1
  have m := h.tail k (h.table.2 _ _ w).1
  exact Fourteen.curl ⟨i.ok a,j.ok b,m.ok c,(h.line u).check i j,(h.line v).check j m,
    (h.line w).check m i,t⟩

end Xinghan.Joint.WindowTen
