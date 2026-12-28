import ThirteenStitchedRim

/-! 从任意一张有向面表中选出一张非零面。允许重复顶点参与不同面。 -/

namespace Xinghan.Joint.Stitched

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

noncomputable def curl (X : Nat → V → Color) (f : Face V) :=
  value X f.1 f.2.1 + value X f.2.1 f.2.2 + value X f.2.2 f.1

theorem charged (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) :
    ∃ t ∈ ts, curl (fly G v l Y α) t ≠ 0 := by
  let X := fly G v l Y α
  let w := fun e : Edge V => value X e.1 e.2
  have skew : ∀ x y, value X x y = -value X y x := fun _ _ => Stitch.reverse_weight _ _
  apply Classical.byContradiction
  intro no
  have zero := Ten.sum_faces w ts (fun t h => by
    have v : curl X t = 0 := Classical.byContradiction fun k => no ⟨t,h,k⟩
    simpa [w,curl,Ten.sides,Int.add_assoc] using v)
  obtain ⟨inner,order⟩ := m.2
  have h := Ten.perm_sum (order.map w)
  simp only [List.map_append,List.sum_append,Ten.sum_opposite w skew inner,zero] at h
  have k : ((Ten.border Y).map w).sum = 2 := rim_sum p bad
  omega

def occurs (ts : List (Face V)) (x y z : V) :=
  (x,y,z) ∈ ts ∨ (y,z,x) ∈ ts ∨ (z,x,y) ∈ ts

theorem occurs.real (m : Surface G.edge Y ts) (h : occurs ts x y z) : tri G x y z := by
  rcases h with h|h|h
  · exact m.1 _ h
  · exact (show tri G y z x from m.1 _ h).turn.turn
  exact (show tri G z x y from m.1 _ h).turn

end Xinghan.Joint.Stitched
