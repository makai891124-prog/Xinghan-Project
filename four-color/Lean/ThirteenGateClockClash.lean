import ThirteenGateClockRows

/-! 第三步的分组按增长定理严格变大。第七步的反向单射排除这件事。 -/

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

variable {b₀ : Bool}

theorem gate.back_rows (h : gate G v Y l i r) (k : gate G v (Flights.spin Y 3) l j b₀)
    (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (t : mask α i = r) :
    ∀ δ ∈ (at_time p bad 3).space, fly G v l (Flights.spin Y 3) δ 7 ∈ p.space := by
  intro δ d
  have ⟨a,e⟩ := (at_time p bad 3).space_spec.mp d
  have q := Completion.other_panel _ a
  have n := at_time q bad 7
  rw [← spin_plus,RootClock.after_ten Y 0] at n
  apply h.mem p n t (h.back k q bad m ((congrFun e j).trans (h.third k p bad m t)))
  intro x u
  rw [fly_fixed _ _ _ _ u,a.2 x (.inl u),fly_fixed _ _ _ _ u]

theorem gate.clash (h : gate G v Y l i r) (k : gate G v (Flights.spin Y 3) l j b₀)
    (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (t : mask α i = r) : False := by
  have q := at_time p bad 3
  have g := growth p q bad m (h.repeats p bad t) (h.forth_rows k p bad m t)
  have z : q.space.map (at_frame G v l (Flights.spin Y 3) 7) ⊆ p.space := by
    intro η e
    obtain ⟨δ,u,rfl⟩ := List.mem_map.mp e
    exact h.back_rows k p bad m t δ u
  have y := (MassClock.different q bad 7).length_le_of_subset z
  rw [List.length_map] at y
  exact Nat.not_le.mpr g y

theorem three (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (a : locked G v Y l)
    (b : locked G v (Flights.spin Y 3) l) : False := by
  obtain ⟨i,r,h⟩ := a
  obtain ⟨_,_,k⟩ := b
  by_cases e : mask α i = r
  · exact h.clash k p bad m e
  exact h.clash k (at_five p bad) bad m (h.after p bad e)

end Xinghan.Joint.GateClock
