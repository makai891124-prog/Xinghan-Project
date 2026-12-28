import ThirteenViewsSites

/-! 实际换色走两步，相当于在五轮上顺走一席。每三步必逢的分组性质在物理五圈上会连续出现。 -/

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

open Xinghan.Fixed (jump)
open Xinghan.Shadow (next)

theorem by_two (o : Seat) : jump (jump o) = next o := by
  cases o <;> rfl

theorem by_five (o : Seat) : jump (jump (jump (jump (jump o)))) = o := by
  cases o <;> rfl

theorem neighboring {P : Seat → Prop}
    (h : ∀ o, P o ∨ P (jump o) ∨ P (jump (jump o))) :
    ∃ o, P o ∧ P (next o) := by
  have some : ∃ i, P i := by
    rcases h .p with x|x|x
    · exact ⟨_,x⟩
    · exact ⟨_,x⟩
    exact ⟨_,x⟩
  obtain ⟨i,a⟩ := some
  by_cases m : P (jump (jump i))
  · exact ⟨i,a,by rw [← by_two]; exact m⟩
  by_cases n : P (jump (jump (jump i)))
  · exact ⟨_,n,by rw [← by_two,by_five]; exact a⟩
  have f := (h (jump i)).resolve_right (fun w => w.elim m n)
  have g := ((h (jump (jump i))).resolve_left m).resolve_left n
  exact ⟨_,g,by rw [← by_two,by_five]; exact f⟩

theorem adjacent_pair (h : scene G s v Y ts) (bad : ¬DoubleUse G v) :
    ∃ o, open_at G s v Y o ∧ open_at G s v Y (next o) :=
  neighboring (triple_window h bad)

end Xinghan.Joint.Views
