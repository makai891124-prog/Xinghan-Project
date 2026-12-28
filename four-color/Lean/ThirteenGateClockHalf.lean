import ThirteenGateClockGate

/-! 一半的容量用尽后，同一个公共邻点上不能再容下另一种分组。 -/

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

theorem half_fixed (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (a : (cut G v).edge (Y .p) i) (b : (cut G v).edge (Y .q) i)
    (full : Full (cut G v).edge (lanePin Y l) α D₀)
    (big : D₀.length ≤ 2 * p.space.length) (u : p.legal β) (e : mask β i = mask α i) :
    mask β = mask α := by
  apply Classical.byContradiction
  intro k
  have d : β ∉ p.space := fun t => k (p.space_spec.mp t).2
  have z : p.sample i (mask α i) (β :: p.space) := by
    refine ⟨List.nodup_cons.mpr ⟨d,p.space_nd⟩,?_⟩
    intro γ r
    rcases List.mem_cons.mp r with rfl|h
    · exact ⟨u,e⟩
    exact ⟨(p.space_spec.mp h).1,congrFun (p.space_spec.mp h).2 i⟩
  have f := z.bound bad a b full
  rw [List.length_cons] at f
  omega

theorem half_gate (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (a : (cut G v).edge (Y .p) i) (b : (cut G v).edge (Y .q) i)
    (full : Full (cut G v).edge (lanePin Y l) α D₀)
    (big : D₀.length ≤ 2 * p.space.length) : gate G v Y l i (mask α i) := by
  have k (δ) (q : Panel G v Y l tones δ) (e : mask δ i = mask α i) (x) (m : x ∈ l) :
      mask δ x = mask α x := by
    have j := (p.finite.2 _ _ a).2
    have c := copy_keeps p q (γ := δ) ⟨q.proper,fun _ _ => rfl⟩
    have h := half_fixed p bad a b full big c (by
      simpa only [mask,copy_inside,ite_eq_left j] using e)
    simpa only [mask,copy_inside,ite_eq_left m] using congrFun h x
  exact ⟨a,b,fun q t u v x m => (k _ q u x m).trans (k _ t v x m).symm⟩

theorem half_locked (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (full : Full (cut G v).edge (lanePin Y l) α D₀)
    (big : D₀.length ≤ 2 * p.space.length) : locked G v Y l := by
  obtain ⟨i,a,b⟩ := (surface_rim m).pq p.wheel
  exact ⟨i,mask α i,half_gate p bad a b full big⟩

end Xinghan.Joint.GateClock
