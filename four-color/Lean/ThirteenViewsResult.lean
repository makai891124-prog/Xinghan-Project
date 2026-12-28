import ThirteenViewsNear

/-! 每份参考行都可在同一张面表上找到其余三份。相邻性按五圈的物理位置计算。 -/

namespace Xinghan.Joint.Views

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

def readable (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
    (ts : List (Face V)) (o : Seat) :=
  (∃ α, Panel G v (pos Y o) (s.erase v) tones α) ∧
    ∀ α, ∀ p : Panel G v (pos Y o) (s.erase v) tones α, visible_four p ts

theorem real_view (h : scene G s v Y ts) (r : open_at G s v Y o) :
    readable G s v Y ts o :=
  ⟨r.1,fun α p => show_all h.sites (r.2 α p)⟩

theorem read_adjacent (h : scene G s v Y ts) (bad : ¬DoubleUse G v) :
    ∃ o, readable G s v Y ts o ∧ readable G s v Y ts (Shadow.next o) := by
  obtain ⟨o,a,b⟩ := adjacent_pair h bad
  exact ⟨o,real_view h a,real_view h b⟩

end Xinghan.Joint.Views
