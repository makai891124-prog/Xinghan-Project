import ThirteenRelayResult

/-! 固定支撑外的颜色，把四份实现搬到任意同色名的参考着色上。比较时只取支撑内的点。 -/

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

noncomputable def copy_inside (l : List V) (α β : V → Color) :=
  fun i => if i ∈ l then α i else β i

theorem copy_keeps (q : Panel G v Y l tones β) (p : Panel G v Y l tones α)
    (m : p.legal γ) : q.legal (copy_inside l γ β) := by
  constructor
  · intro i j e
    obtain ⟨a,b⟩ := q.finite.2 _ _ e
    rw [copy_inside,copy_inside,ite_eq_left a,ite_eq_left b]
    exact m.1 _ _ e
  intro i n
  unfold copy_inside
  split
  · exact (m.2 _ n).trans (by
      rcases n with k|⟨a,rfl⟩
      · contradiction
      exact fixed_chart p q a)
  rfl

theorem copy_ne (β : V → Color) (m : p.legal γ) (n : p.legal δ)
    (e : mask γ ≠ mask δ) :
    mask (copy_inside l γ β) ≠ mask (copy_inside l δ β) := by
  intro k
  apply e
  funext i
  by_cases t : i ∈ l
  · have f := congrFun k i
    simpa only [mask,copy_inside,ite_eq_left t] using f
  rw [mask,mask,m.2 _ (.inl t),n.2 _ (.inl t)]

structure group4 (p : Panel G v Y l tones α) (γ δ η θ : V → Color) : Prop where
  a : p.legal γ
  b : p.legal δ
  c : p.legal η
  d : p.legal θ
  ab : mask γ ≠ mask δ
  ac : mask γ ≠ mask η
  bc : mask δ ≠ mask η
  da : mask θ ≠ mask γ
  db : mask θ ≠ mask δ
  dc : mask θ ≠ mask η

theorem group4.transfer (h : group4 p γ δ η θ) (q : Panel G v Y l tones β) :
    group4 q (copy_inside l γ β) (copy_inside l δ β)
      (copy_inside l η β) (copy_inside l θ β) :=
  ⟨copy_keeps q p h.a,copy_keeps q p h.b,copy_keeps q p h.c,copy_keeps q p h.d,
    copy_ne _ h.a h.b h.ab,copy_ne _ h.a h.c h.ac,copy_ne _ h.b h.c h.bc,
    copy_ne _ h.d h.a h.da,copy_ne _ h.d h.b h.db,copy_ne _ h.d h.c h.dc⟩

end Xinghan.Joint.Views
