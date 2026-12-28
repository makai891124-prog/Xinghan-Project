import ThirteenGateClockThree

/-! 从一点读数恢复整张分组时，同时固定支撑外的原背景。 -/

namespace Xinghan.Joint.GateClock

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
open Xinghan.Joint.Fourteen (gap off)
variable {X : Nat → V → Color}

open Xinghan.Joint.WindowTen (same run exchange first_ten)

open Xinghan.Joint.Offset (Tape)

open Xinghan.Joint.RootClock (tape at_n root_ink mark stable)
open Xinghan.Joint.Overlaps (returned along)
variable {Z' : Nat → V → Color}

open Xinghan.Joint.Stitched (witness aligned force changed alike line_up)
variable {D₀ D₁ D₂ : List (V → Color)}

open Xinghan.Joint.MassClock (recurrent growth at_frame)
open Xinghan.Joint.Translate (advance gap_five)
variable {r : Bool}

theorem gate.mem (h : gate G v Y l i r) (p : Panel G v Y l tones α)
    (q : Panel G v Y l tones β) (t : mask α i = r) (u : mask β i = r)
    (e : ∀ x ∉ l, β x = α x) : β ∈ p.space := by
  refine p.space_spec.mpr ⟨⟨q.proper,?_⟩,?_⟩
  · intro x k
    rcases k with a|⟨o,rfl⟩
    · exact e x a
    exact fixed_chart q p _
  funext x
  by_cases k : x ∈ l
  · exact h.fix q p u t _ k
  exact congrArg Prod.fst (e _ k)

theorem gate.repeats (h : gate G v Y l i r) (p : Panel G v Y l tones α)
    (bad : ¬DoubleUse G v) (t : mask α i = r) : recurrent p := by
  intro δ d
  have ⟨a,e⟩ := p.space_spec.mp d
  have q := Completion.other_panel p a
  have n := at_time q bad 10
  rw [RootClock.after_ten Y 0] at n
  apply h.mem p n t (h.ten q bad ((congrFun e i).trans t))
  intro x m
  exact (fly_fixed _ _ _ _ m 10).trans (a.2 _ (.inl m))

variable {b₀ : Bool}

theorem gate.forth_rows (h : gate G v Y l i r) (k : gate G v (Flights.spin Y 3) l j b₀)
    (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (t : mask α i = r) :
    ∀ δ ∈ p.space, fly G v l Y δ 3 ∈ (at_time p bad 3).space := by
  intro δ d
  have ⟨a,e⟩ := p.space_spec.mp d
  have q := Completion.other_panel p a
  apply k.mem (at_time p bad 3) (at_time q bad 3) (h.third k p bad m t)
    (h.third k q bad m ((congrFun e i).trans t))
  intro x u
  rw [fly_fixed _ _ _ _ u,fly_fixed _ _ _ _ u,a.2 x (.inl u)]

end Xinghan.Joint.GateClock
