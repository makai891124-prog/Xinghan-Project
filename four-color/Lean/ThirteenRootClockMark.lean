import ThirteenRootClockRim

/-! 由换色前后的一对颜色识别真实 AC 根区。新第一位为零恰好表示旧点属于 AC。 -/

namespace Xinghan.Joint.RootClock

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

open Xinghan.Fixed (Block)

theorem marked (G : Graph V) (v : V) (Y : Seat → V) (α : V → Color) (m : i ∈ l) :
    mark (α i) (hop G v l Y α i) ↔ Block G v Y .p tones α i := by
  rw [inside _ _ _ _ m]
  change mark (α i) (retag (Kempe.paint α (tones .A) (tones .C)
    (Block G v Y .p tones α) i)) ↔ _
  by_cases h : Block G v Y .p tones α i
  · rw [Kempe.paint_in h]
    refine iff_of_true ?_ h
    rcases h.ends with b|b
    · rw [b,Kempe.flip_left]
      exact .inl ⟨rfl,rfl⟩
    rw [b,Kempe.flip_right]
    exact .inr ⟨rfl,rfl⟩
  rw [Kempe.paint_out h]
  refine iff_of_false ?_ h
  rintro (⟨g,e⟩|⟨g,e⟩) <;> rw [g] at e <;> contradiction

theorem pair_ac (G : Graph V) (v : V) (Y : Seat → V) (α : V → Color) (m : i ∈ l) :
    Two α (tones .A) (tones .C) i ↔ mask (hop G v l Y α) i = false := by
  change _ ↔ (hop G v l Y α i).1 = false
  rw [inside _ _ _ _ m]
  change _ ↔ mask (step G v Y α) i = false
  rw [(one_record _ _ _ _ _).1,Two]
  obtain ⟨x,y⟩ := α i
  cases x <;> cases y <;> simp [tones,next_bit]

end Xinghan.Joint.RootClock
