import ThirteenWindowsFilm

/-! 从连续三次 D 信号恢复四种颜色。每个三角面都用同一个时序函数。 -/

namespace Xinghan.Joint.Windows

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

open Xinghan.Joint.Fourteen (Signal Clip Side gap off weight)
variable {X : Nat → V → Color}

theorem film.three (f : film G l Y X) (m : i ∈ l) (t : Nat) (k : t ≤ 12) :
    gap (dAt X i t) (dAt X i (t+1)) (dAt X i (t+2)) ∧
    (off (dAt X i t) (dAt X i (t+1)) (dAt X i (t+2)) ↔ X (t+2) i = tones .A) ∧
    (dAt X i t ∨ dAt X i (t+1) ↔ mask (X (t+2)) i = true) := by
  obtain ⟨a,b⟩ := f.reading m t k
  rw [a,b]
  exact alone _

theorem film.clip (f : film G l Y X) (h : stillD X l) (k : stillMask X l)
    (m : i ∈ l) : Clip (dAt X i) := by
  refine ⟨fun t b => (f.three m t b).1,h i m,?_⟩
  have a : dAt X i 2 ∨ dAt X i 3 ↔ mask (X 4) i = true :=
    (f.three m 2 (by omega)).2.2
  rw [a,k i m]
  exact (f.three m 12 (by omega)).2.2.symm

theorem film.side (f : film G l Y X) (e : G.edge i j) : Side (dAt X i) (dAt X j) := by
  obtain ⟨a,b⟩ := f.table.2 _ _ e
  refine ⟨fun t k r => f.good t (by omega) _ _ e (r.1.trans r.2.symm),?_⟩
  intro t k s
  exact f.good (t+2) (by omega) _ _ e
    (((f.three a t k).2.1.mp s.1).trans ((f.three b t k).2.1.mp s.2).symm)

noncomputable def flow (X : Nat → V → Color) (i j : V) :=
  weight (Fourteen.read (dAt X i)) (Fourteen.read (dAt X j))

theorem film.closed (f : film G l Y X) (h : stillD X l) (k : stillMask X l)
    (a : G.edge x y) (b : G.edge y z) (c : G.edge z x) :
    flow X x y + flow X y z + flow X z x = 0 :=
  Fourteen.triangle (f.clip h k (f.table.2 _ _ a).1) (f.clip h k (f.table.2 _ _ b).1)
    (f.clip h k (f.table.2 _ _ c).1) (f.side a) (f.side b) (f.side c)

end Xinghan.Joint.Windows
