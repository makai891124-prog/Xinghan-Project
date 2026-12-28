import ThirteenWindowsResult

/-! 每次只在支撑内使用新颜色，外部沿用原值。因此同一位置的前后两次着色可以直接比较。 -/

namespace Xinghan.Joint.Flights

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

noncomputable def hop (G : Graph V) (v : V) (l : List V) (Y : Seat → V) (α : V → Color) :=
  copy_inside l (step G v Y α) α

theorem inside (G : Graph V) (v : V) (Y : Seat → V) (α : V → Color) (m : i ∈ l) :
    hop G v l Y α i = step G v Y α i := ite_eq_left m

theorem outside (G : Graph V) (v : V) (Y : Seat → V) (α : V → Color) (m : i ∉ l) :
    hop G v l Y α i = α i := ite_eq_right m

theorem rim_mem (p : Panel G v Y l tones α) (j : Seat) : Y j ∈ l :=
  (p.finite.2 _ _ (p.wheel.edge j)).1

theorem new_panel (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) :
    Panel G v (roll Y) l tones (hop G v l Y α) := by
  have t := next_panel p bad
  refine ⟨t.wheel,t.finite,?_,⟨t.chart.separate,?_⟩,t.pair⟩
  · intro i j e
    obtain ⟨a,b⟩ := p.finite.2 _ _ e
    rw [inside _ _ _ _ a,inside _ _ _ _ b]
    exact t.proper _ _ e
  intro j
  simp only [Function.comp_apply]
  rw [inside _ _ _ _ (rim_mem t _)]
  exact t.chart.read j

theorem hop_inj (p : Panel G v Y l tones α) (q : Panel G v Y l tones β)
    (h : hop G v l Y α = hop G v l Y β) : α = β := by
  apply step_inj G v Y
  funext i
  have eq := congrFun h i
  by_cases m : i ∈ l
  · rwa [inside _ _ _ _ m,inside _ _ _ _ m] at eq
  rw [outside _ _ _ _ m,outside _ _ _ _ m] at eq
  rw [fixed_outside p m,fixed_outside q m,eq]

end Xinghan.Joint.Flights
