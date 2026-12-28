import ThirteenCompletionResult

/-! 每走一步都把新五圈重新命名成同一组二位码。先换 AC 根分量，再作全图颜色置换。 -/

namespace Xinghan.Joint.Relay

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

def roll (Y : Seat → V) := pos Y .s
def retag (t : Color) : Color := (xor t.1 t.2,!t.2)

theorem retag_inj : Function.Injective retag := by
  have inv (t : Color) : (xor (retag t).1 (!(retag t).2),!(retag t).2) = t := by
    obtain ⟨x,y⟩ := t
    cases x <;> cases y <;> rfl
  intro a b e
  exact (inv a).symm.trans (by rw [e,inv])

theorem retag_ink (i : Ink) : retag (tones (Shadow.tau i)) = tones i := by
  cases i <;> rfl

noncomputable def step (G : Graph V) (v : V) (Y : Seat → V) (α : V → Color) : V → Color :=
  retag ∘ Fixed.move G v Y .p tones α

theorem step_inj (G : Graph V) (v : V) (Y : Seat → V) : Function.Injective (step G v Y) := by
  intro a b e
  have t : Fixed.move G v Y .p tones a = Fixed.move G v Y .p tones b :=
    funext fun i => retag_inj (congrFun e i)
  exact (Fixed.move_twice _ _ _ _ _ a).symm.trans (by rw [t,Fixed.move_twice])

theorem next_panel (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) :
    Panel G v (roll Y) l tones (step G v Y α) := by
  have t := Fixed.move_chart p.wheel p.chart (fun k =>
    bad (Fixed.collision_wins p.wheel p.proper p.chart k))
  refine ⟨p.wheel.view .s,p.finite,?_,⟨fun {_ _} e => separate e,?_⟩,rfl⟩
  · intro i j m e
    exact Fixed.move_good p.proper Y .p tones i j m (retag_inj e)
  intro i
  have e := (congrArg retag (t.read i)).trans (retag_ink _)
  cases i <;> exact e

end Xinghan.Joint.Relay
