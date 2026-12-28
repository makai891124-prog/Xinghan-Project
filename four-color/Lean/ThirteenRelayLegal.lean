import ThirteenRelayBit

/-! 不同的内部实现可以同时前进一步。五个边界色和支撑外取值仍然相同。 -/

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

variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {r₀ : Panel G v Y l tones γ} {D₀ : List (V → Color)}

theorem fixed_outside (p : Panel G v Y l tones α) (m : i ∉ l) :
    step G v Y α i = retag (α i) :=
  congrArg retag (Fixed.run5_off p.wheel p.finite m α tones 1)

theorem fixed_chart (p : Panel G v Y l tones α) (q : Panel G v Y l tones β)
    (i : Seat) : α (Y i) = β (Y i) := by
  have e := (p.chart.read i).trans (q.chart.read i).symm
  cases i <;> exact e

theorem next_legal (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (k : p.legal β) : (next_panel p bad).legal (step G v Y β) := by
  have q := Completion.other_panel p k
  have g := next_panel q bad
  refine ⟨g.proper,?_⟩
  intro i m
  rcases m with a|⟨j,rfl⟩
  · rw [fixed_outside p a,fixed_outside q a,k.2 i (.inl a)]
  exact fixed_chart g (next_panel p bad) j

theorem legal_eq (p : Panel G v Y l tones α) (q : Panel G v Y l tones β)
    (h : Same (lanePin Y l) α β) : p.legal = q.legal := by
  funext d
  apply propext
  exact ⟨fun g => ⟨g.1,fun _ t => (g.2 _ t).trans (h _ t).symm⟩,
    fun g => ⟨g.1,fun _ t => (g.2 _ t).trans (h _ t)⟩⟩

end Xinghan.Joint.Relay
