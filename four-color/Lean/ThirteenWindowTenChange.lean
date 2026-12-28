import ThirteenWindowTenRim

/-! 所有 BC 点若都保向，同一条边权会消去整张图。十步分组复原时至少有一个 BC 点翻动。 -/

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

theorem run.at_eight (h : run G l Y X) (m : i ∈ l) :
    gap (X 6 i = tones .D) (X 7 i = tones .D) (X 8 i = tones .D) ∧
    (off (X 6 i = tones .D) (X 7 i = tones .D) (X 8 i = tones .D) ↔ X 8 i = tones .A) :=
  ⟨(h.three m (show 8 ≤ 10 by omega)).1,(h.three m (show 8 ≤ 10 by omega)).2.1⟩

theorem run.hit (h : run G l Y X) (k : ∀ i ∈ l, X 0 i = tones .C ↔ X 10 i = tones .C)
    (a : G.edge x y) (b : G.edge y z) (c : G.edge z x) : meet_face X x y z := by
  have one (i : V) (m : i ∈ l) : X 0 i = tones .C ↔ X 8 i = tones .D :=
    (k i m).trans (h.readC m (show 10 ≤ 10 by omega)).symm
  obtain ⟨mx,my⟩ := h.table.2 _ _ a
  have mz := (h.table.2 _ _ c).1
  rw [meet_face,one _ mx,one _ my,one _ mz]
  have near {u v : V} (e : G.edge u v) (t : Nat) (r : t ≤ 10) (i : Ink) :
      ¬ (X t u = tones i ∧ X t v = tones i) :=
    fun p => h.good t r _ _ e (p.1.trans p.2.symm)
  have p := near a 7 (by omega) .D
  have q := near b 7 (by omega) .D
  have r := near c 7 (by omega) .D
  have s := near a 8 (by omega) .A
  have t := near b 8 (by omega) .A
  have u := near c 8 (by omega) .A
  have i := (h.at_eight mx).2
  have j := (h.at_eight my).2
  have n := (h.at_eight mz).2
  unfold off at i j n
  grind only

theorem run.changeC (h : run G l Y X) (r : RimLaw G.edge Y) (m : same X l 0 10) :
    ∃ i ∈ l, ¬ (X 0 i = tones .C ↔ X 10 i = tones .C) := by
  apply Classical.byContradiction
  intro n
  have k : ∀ i ∈ l, X 0 i = tones .C ↔ X 10 i = tones .C :=
    fun i a => Classical.byContradiction fun u => n ⟨i,a,u⟩
  apply h.obstruction r m _ (fun _ _ _ => h.hit k)
  intro i a e
  have g : X 8 i = tones .D := (h.readC a (show 10 ≤ 10 by omega)).mpr ((k i a).mp e.1)
  exact (h.at_eight a).1.2.1 ⟨e.2,g⟩

end Xinghan.Joint.WindowTen
