import ThirteenViewsChange

/-! 四种分组的六对差别逐一在同一张面表上读出。没有要求六个不同的点。 -/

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

def visible_four (p : Panel G v Y l tones α) (ts : List (Face V)) :=
  ∃ β γ δ, p.legal β ∧ p.legal γ ∧ p.legal δ ∧
    differ ts Y α β ∧ differ ts Y α γ ∧ differ ts Y β γ ∧
    differ ts Y δ α ∧ differ ts Y δ β ∧ differ ts Y δ γ

theorem show_all (r : TableCore.roster ts l) (h : four p) : visible_four p ts := by
  obtain ⟨β,γ,δ,a,b,c,d,e,f,g,i,j⟩ := h
  have same {x y : V → Color} (u : p.legal x) (v : p.legal y) :
      Same (lanePin Y l) x y :=
    fun _ m => (v.2 _ m).trans (u.2 _ m).symm
  have self : p.legal α := ⟨p.proper,fun _ _ => rfl⟩
  exact ⟨β,γ,δ,a,b,c,real_difference r a.2 d,real_difference r b.2 e,
    real_difference r (same a b) f,real_difference r (same c self) g,
    real_difference r (same c a) i,real_difference r (same c b) j⟩

theorem roll_pos (Y : Seat → V) (o : Seat) :
    roll (pos Y o) = pos Y (Fixed.jump o) := by
  funext i
  cases o <;> cases i <;> rfl

def open_at (G : Graph V) (s : List V) (v : V) (Y : Seat → V) (o : Seat) :=
  rich G v (pos Y o) (s.erase v)

theorem triple_window (h : scene G s v Y ts) (bad : ¬DoubleUse G v) (o : Seat) :
    open_at G s v Y o ∨ open_at G s v Y (Fixed.jump o) ∨
      open_at G s v Y (Fixed.jump (Fixed.jump o)) := by
  obtain ⟨α,p⟩ := (h.views o).first
  rcases one_in_three p bad (h.views o).table.1 h.span with k|k|k
  · exact .inl (rich_of k)
  · have q := rich_of k
    rw [roll_pos] at q
    exact .inr (.inl q)
  have q := rich_of k
  rw [roll_pos,roll_pos] at q
  exact .inr (.inr q)

end Xinghan.Joint.Views
