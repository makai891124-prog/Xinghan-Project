import ThirteenRelayUnique

/-! 半数大块内的每一份实现前进一步，都独占新位置的一个分组。 -/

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

theorem roll_back (Y : Seat → V) (i : Seat) : ∃ j, roll Y j = Y i := by
  exact ⟨Shadow.next (Shadow.next i),by cases i <;> rfl⟩

theorem next_unique (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (rim : RimLaw (cut G v).edge Y) (full : Full (cut G v).edge (lanePin Y l) α D₀)
    (big : 2 * p.space.length = D₀.length) (m : β ∈ p.space) :
    unique_row (next_panel p bad) (step G v Y β) := by
  refine rooted_unique _ (next_legal p bad (p.space_spec.mp m).1) ?_
  intro i mi
  obtain ⟨a,b,ne,t,h⟩ := pair_bit (β i)
  obtain ⟨j,z⟩ := p.large_pinned bad rim full big m a b ne mi h
  obtain ⟨k,e⟩ := roll_back Y j
  exact ⟨k,by rw [e]; exact to_reach G v Y t z⟩

end Xinghan.Joint.Relay
