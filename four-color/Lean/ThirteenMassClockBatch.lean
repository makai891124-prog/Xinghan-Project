import ThirteenMassClockRoom

/-! 三步错位的整批不相容定理。只要求第 4 帧和第 11 帧分别用满各自分组。 -/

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

variable {Z₀ Z₁ : Seat → V}

theorem batch (bad : ¬DoubleUse G v) (m : Surface (cut G v).edge Y ts)
    (p : Panel G v Z₀ l tones α) (q : Panel G v Z₁ l tones β)
    (nd : D₀.Nodup) (ok : ∀ δ ∈ D₀, Panel G v Y l tones δ)
    (a : ∀ δ ∈ D₀, fly G v l Y δ 1 ∈ p.space)
    (b : (D₀.map (at_frame G v l Y 4)).Perm q.space)
    (c : (D₀.map (at_frame G v l Y 11)).Perm p.space)
    (d : ∀ δ ∈ D₀, fly G v l Y δ 14 ∈ q.space) : False := by
  have h (δ) (k : δ ∈ D₀) : fly G v l Y δ 4 ∈ q.space :=
    b.mem_iff.mp (List.mem_map.mpr ⟨δ,k,rfl⟩)
  have j (δ) (k : δ ∈ D₀) : fly G v l Y δ 11 ∈ p.space :=
    c.mem_iff.mp (List.mem_map.mpr ⟨δ,k,rfl⟩)
  have e (δ) (k : δ ∈ D₀) : returned (fly G v l Y δ) l 1 :=
    fun i _ => congrFun (in_block p (a δ k) (j δ k)) i
  have f (δ) (k : δ ∈ D₀) : returned (fly G v l Y δ) l 4 :=
    fun i _ => congrFun (in_block q (h δ k) (d δ k)) i
  have w := c.length_eq
  rw [List.length_map] at w
  obtain ⟨δ,r⟩ := List.exists_mem_of_ne_nil D₀ (List.ne_nil_of_length_pos (w.symm ▸ p.space_pos))
  obtain ⟨x,_,_,_,_,⟨A,B,C,D⟩,carry⟩ := witness (ok δ r) bad m (e δ r) (f δ r)
  refine no_room q p nd b c δ r (d δ r) (a δ r) D A B C ?_
  intro η t
  exact carry η (ok η t) (fun i _ => congrFun (in_block p (a δ r) (a η t)) i)
    (fun i _ => congrFun (in_block q (h δ r) (h η t)) i) (line_up (ok η t) bad (e η t) (f η t))

end Xinghan.Joint.MassClock
