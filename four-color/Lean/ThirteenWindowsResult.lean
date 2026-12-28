import ThirteenWindowsRim

/-! 十四步内的两个十步窗口。只要求给出的十五帧和边界消去律，不限制分组数或分量大小。 -/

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

theorem incompatible (f : film G l Y X) (r : RimLaw G.edge Y)
    (h : stillD X l) (k : stillMask X l) : False := by
  have m := r (flow X) (fun _ _ => Fourteen.reverse_weight _ _)
    (fun _ _ _ e t s => f.closed h k e t s)
  have n := f.rim_sum
  omega

theorem moved (f : film G l Y X) (r : RimLaw G.edge Y) (k : stillMask X l) :
    ∃ i ∈ l, ¬ (X 0 i = tones .D ↔ X 10 i = tones .D) := by
  apply Classical.byContradiction
  intro h
  exact incompatible f r (fun i m => Classical.byContradiction fun u => h ⟨i,m,u⟩) k

theorem switched (f : film G l Y X) (r : RimLaw G.edge Y) (h : stillD X l) :
    ∃ i ∈ l, mask (X 4) i ≠ mask (X 14) i := by
  apply Classical.byContradiction
  intro k
  exact incompatible f r h (fun i m => Classical.byContradiction fun u => k ⟨i,m,u⟩)

end Xinghan.Joint.Windows
