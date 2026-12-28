import ThirteenMassClockBatch

/-! 任意批次从某一分组出发，逐帧单射。平移时只改变观察位置。 -/

namespace Xinghan.Joint.MassClock

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate)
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

variable {q' : Panel G v Z l tones β}

theorem different (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (t : Nat) :
    (p.space.map (at_frame G v l Y t)).Nodup :=
  Twin.inject_on_list p.space_nd _ (fun _ m _ h =>
    fly_inj (Completion.other_panel p (p.space_spec.mp m).1)
      (Completion.other_panel p (p.space_spec.mp h).1) bad t)

theorem lands (p : Panel G v Y l tones α) (q : Panel G v Z l tones β)
    (bad : ¬DoubleUse G v) {t : Nat} (h : ∀ δ ∈ p.space, fly G v l Y δ t ∈ q.space)
    (bound : q.space.length ≤ p.space.length) :
    (p.space.map (at_frame G v l Y t)).Perm q.space := by
  have sub : p.space.map (at_frame G v l Y t) ⊆ q.space := by
    intro γ m
    obtain ⟨δ,k,rfl⟩ := List.mem_map.mp m
    exact h _ k
  have d := different p bad t
  have k := d.length_le_of_subset sub
  apply subset_perm_of_nodup d sub
  rw [List.length_map] at k ⊢
  omega

theorem shifted (G : Graph V) (v : V) (l : List V) (Y : Seat → V)
    (D₀ : List (V → Color)) (n k : Nat) :
    (D₀.map (at_frame G v l Y n)).map (at_frame G v l (Flights.spin Y n) k) =
      D₀.map (at_frame G v l Y (n+k)) := by
  rw [List.map_map]
  exact congrArg (fun f => D₀.map f) (funext fun δ => (fly_plus G v l Y δ n k).symm)

theorem slide (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : γ ∈ p.space.map (at_frame G v l Y n)) :
    Panel G v (Flights.spin Y n) l tones γ := by
  obtain ⟨δ,h,rfl⟩ := List.mem_map.mp m
  exact at_time (Completion.other_panel p (p.space_spec.mp h).1) bad n

end Xinghan.Joint.MassClock
