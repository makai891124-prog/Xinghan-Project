import ThirteenNeighborReturn

/-! 从另一侧任取一行。从它的下一步开始，第零帧与第十帧的 D 集相同，第四帧与第十四帧的分组相同。 -/

namespace Xinghan.Joint.Neighbor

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
variable {u₁ : (cut G v).edge (Y .p) i} {u₂ : (cut G v).edge (Y .q) i}

theorem two.clash (t : two p bad δ η θ ι)
    (u : (cut G v).edge (Y .p) i) (w : (cut G v).edge (Y .q) i)
    (m : p.legal β) (e : mask β i ≠ mask δ i)
    (r : RimLaw (cut G v).edge (roll Y)) : False := by
  let f := lap G v l Y
  have k : p.legal (f β) := lap_legal p bad m
  have a : mask (f β) = mask δ := t.again u w m e
  have h : p.legal (f (f β)) := lap_legal p bad k
  have d : mask (f (f β)) i ≠ mask δ i := by
    change mask (lap G v l Y (f β)) i ≠ _
    rw [lap_bit p bad u w k,a]
    simp
  have b : mask (f (f (f β))) = mask δ := t.again u w h d
  apply incompatible (slice (Completion.other_panel p m) bad 1) r
  · intro x z
    change hop G v l Y β x = tones .D ↔ fly G v l Y β (5+(5+1)) x = tones .D
    rw [more_steps,more_steps]
    exact (t.to_D m e z).trans (t.to_D h d z).symm
  intro x _
  change mask (f β) x = mask (fly G v l Y β (5+(5+5))) x
  rw [more_steps,more_steps,a]
  exact congrFun b.symm x

theorem two.impossible (t : two p bad δ η θ ι) (m : Surface (cut G v).edge Y ts) :
    False := by
  obtain ⟨i,u,w⟩ := (surface_rim m).pq p.wheel
  have h : mask (lap G v l Y δ) i ≠ mask δ i := by
    rw [lap_bit p bad u w t.left.ok]
    simp
  exact t.clash u w (lap_legal p bad t.left.ok) h (surface_rim (roll_table m))

end Xinghan.Joint.Neighbor
