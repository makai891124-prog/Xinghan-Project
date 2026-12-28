import ThirteenGateClockResult

/-! 三种分组中的一块必占一半。这里直接使用同一公共邻点的二分。 -/

namespace Xinghan.Joint.FourSeats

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

open Xinghan.Joint.GateClock (locked below_half below separated half_locked)
open Xinghan.Joint.Views (readable real_view rich_of)
open Xinghan.Shadow (next)

variable {r₀ : Panel G v Y l tones γ}

theorem matching (h : Trio p q r₀) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts)
    (a : (cut G v).edge (Y .p) i) (b : (cut G v).edge (Y .q) i)
    (e : mask β i = mask γ i) : locked G v Y l := by
  have ⟨_,d,k⟩ := h.weights bad (surface_rim m) a b e
  apply half_locked p bad m h.full
  simp only [List.length_append]
  omega

theorem trio_locked (h : Trio p q r₀) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) : locked G v Y l := by
  obtain ⟨i,a,b⟩ := (surface_rim m).pq p.wheel
  by_cases e : mask β i = mask γ i
  · exact matching h bad m a b e
  by_cases f : mask γ i = mask α i
  · exact matching h.rot bad m a b f
  exact matching h.rot.rot bad m a b
    (by cases x : mask α i <;> cases y : mask β i <;> cases z : mask γ i <;> simp [x,y,z] at *)

theorem fourth (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (u : ¬locked G v Y l) : four p := by
  apply Classical.byContradiction
  intro n
  obtain ⟨β,γ,t,z,a,b,d,e,f⟩ :=
    three_masks p.wheel p.finite p.proper p.chart p.pair m bad
  let q := Completion.other_panel p (β := β) ⟨t,a⟩
  let r := Completion.other_panel p (β := γ) ⟨z,b⟩
  apply u
  apply trio_locked (p := p) (q := q) (r₀ := r) _ bad m
  refine ⟨a,b,d.symm,e.symm,f.symm,?_⟩
  intro δ v
  apply Classical.byContradiction
  intro no
  exact n ⟨β,γ,δ,⟨t,a⟩,⟨z,b⟩,v,d.symm,e.symm,f.symm,
    (not_or.mp no).1,not_or.mp (not_or.mp no).2⟩

end Xinghan.Joint.FourSeats
