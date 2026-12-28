import ThirteenRootClockMark

/-! 固定起点与支撑。换色后整张分组相同，则换色前从根走出的旧路径在两份实现中逐点同色。 -/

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

def agree (G : Graph V) (v : V) (l : List V) (Y : Seat → V) (α β : V → Color) :=
  ∀ i ∈ l, mask (hop G v l Y α) i = mask (hop G v l Y β) i

theorem common (p : Panel G v Y l tones α) (q : Panel G v Y l tones β)
    (h : agree G v l Y α β) (r : Block G v Y .p tones α i) :
    Block G v Y .p tones β i ∧ α i = β i := by
  change Link _ _ _ _ (Y .p) _ at r
  change Link _ _ _ _ (Y .p) _ ∧ _
  induction r with
  | start =>
    have t : β (Y .p) = tones .A := q.chart.read .p
    exact ⟨Walk.start (.inl t),fixed_chart p q .p⟩
  | @step u i r e a ih =>
    have m : (cut G v).edge u i := undirect e
    have j := (p.finite.2 _ _ m).2
    have b := (pair_ac G v Y β j).mpr
      ((h i j).symm.trans ((pair_ac G v Y α j).mp a))
    refine ⟨ih.1.step e b,?_⟩
    have near := p.proper _ _ m
    have next := q.proper _ _ m
    have t := r.ends
    have k := ih.2
    unfold Two at a b t
    grind only

theorem inherited (p : Panel G v Y l tones α) (q : Panel G v Y l tones β)
    (h : agree G v l Y α β) (m : i ∈ l) :
    (mark (α i) (hop G v l Y α i) ↔ mark (β i) (hop G v l Y β i)) ∧
    (mark (α i) (hop G v l Y α i) → hop G v l Y α i = hop G v l Y β i) := by
  rw [marked _ _ _ _ m,marked _ _ _ _ m]
  refine ⟨⟨fun e => (common p q h e).1,
    fun e => (common q p (fun i m => (h i m).symm) e).1⟩,?_⟩
  intro e
  obtain ⟨t,k⟩ := common p q h e
  rw [inside _ _ _ _ m,inside _ _ _ _ m]
  change retag (Kempe.paint α (tones .A) (tones .C) (Block G v Y .p tones α) i) =
    retag (Kempe.paint β (tones .A) (tones .C) (Block G v Y .p tones β) i)
  rw [Kempe.paint_in e,Kempe.paint_in t,k]

end Xinghan.Joint.RootClock
