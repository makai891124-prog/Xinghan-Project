import ThirteenTranslateName

/-! 同一根路径在变更色名后仍可逐边使用，分支合并不改变终点。 -/

namespace Xinghan.Joint.Translate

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
open Xinghan.Joint.Fourteen (Signal Tail Line Read gap off weight)
variable {X : Nat → V → Color}

open Xinghan.Joint.WindowTen (same run exchange first_ten)

open Xinghan.Fixed (Block move paletteAt turn run5 back5)
open Xinghan.Joint.Overlaps (returned along)
variable {ξ : Color → Color} {ρ : Ink → Color}

theorem transfer_two (inj : Function.Injective ξ) (k : ∀ j, ξ (ρ j) = tones j)
    (h : ∀ i ∈ l, ξ (α i) = β i) (m : i ∈ l) :
    Two α (ρ .A) (ρ .C) i ↔ Two β (tones .A) (tones .C) i := by
  rw [Two,Two,← h i m,← k .A,← k .C,inj.eq_iff,inj.eq_iff]

theorem walk_on (full : Supports (cut G v) l) (m : u ∈ l)
    (k : ∀ j ∈ l, S j → T j) (w : Walk (cut G v).edge S u i) :
    Walk (cut G v).edge T u i := by
  induction w with
  | start h => exact .start (k _ m h)
  | step _ e h ih =>
    apply Walk.step ih e
    exact k _ (e.elim (fun a => (full.2 _ _ a).2) (fun a => (full.2 _ _ a).1)) h

theorem lift_link (inj : Function.Injective ξ) (k : ∀ j, ξ (ρ j) = tones j)
    (h : ∀ i ∈ l, ξ (α i) = β i) (full : Supports (cut G v) l) (m : u ∈ l) :
    Link (cut G v).edge α (ρ .A) (ρ .C) u i ↔ Link (cut G v).edge β (tones .A) (tones .C) u i :=
  ⟨walk_on full m (fun _ j => (transfer_two inj k h j).mp),
    walk_on full m (fun _ j => (transfer_two inj k h j).mpr)⟩

theorem move_comm (inj : Function.Injective ξ) (k : ∀ j, ξ (ρ j) = tones j)
    (h : ∀ i ∈ l, ξ (α i) = β i) (w : Wheel G v Y) (full : Supports (cut G v) l)
    (u : i ∈ l) (o : Seat) :
    ξ (move G v Y o ρ α i) = move G v (pos Y o) .p tones β i := by
  have start : pos Y o .p ∈ l := Fixed.in_table w full (Shadow.atSeat o .p)
  have e : Block G v Y o ρ α i ↔ Block G v (pos Y o) .p tones β i := lift_link inj k h full start
  unfold move Kempe.switchAt
  by_cases b : Block G v Y o ρ α i
  · rw [Kempe.paint_in b,Kempe.paint_in (e.mp b),flip_named inj,k,k,h i u]
  · rw [Kempe.paint_out b,Kempe.paint_out (mt e.mpr b),h i u]

end Xinghan.Joint.Translate
