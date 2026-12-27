import ThirteenDiscCone

/-! 从五席沿可见边抵达每个表内点，剥面前无需另假定图连通。 -/

namespace Xinghan.Joint.Disc

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}


theorem rim_join (w : Fixed.Wheel G v Y) (h : outer Y x y) :
    Walk (cut G v).edge (fun _ => True) (Y .p) x := by
  let A := fun i => Walk (cut G v).edge (fun _ => True) (Y .p) (Y i)
  have p : A .p := .start trivial
  have q : A .q := p.step (.inl (w.edge .p)) trivial
  have r : A .r := q.step (.inl (w.edge .q)) trivial
  have s : A .s := r.step (.inl (w.edge .r)) trivial
  have t : A .t := s.step (.inl (w.edge .s)) trivial
  have e : x = Y .p ∨ x = Y .q ∨ x = Y .r ∨ x = Y .s ∨ x = Y .t := by
    simp only [outer,border,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at h
    grind only
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact p
  · exact q
  · exact r
  · exact s
  exact t

theorem disc_join (w : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs)
    (r : roster fs s) : joined (cut G v) s (Y .p) := by
  refine ⟨(r.2 _).mpr (see_seat w m.1 _),?_⟩
  intro i k
  have f : Support.forest (cut G v) (fun _ => ¬True) := fun _ _ _ n => (n trivial).elim
  apply all_reached (minimalFlow.of_min m (rim_clean w)) m.1.1 f _ _ ((r.2 _).mp k) trivial
    (K := fun j => Walk (cut G v).edge (fun _ => True) (Y .p) j)
  · intro a b _ h
    apply rim_join w (y := b)
    exact net_mem fun z => h ((side_sum m.1 (unit_skew _ _)).trans z)
  intro a b _ _ e h
  exact h.step (.inl (adjacent_table e m.1)) trivial

theorem prepared (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (r : roster fs s) : ready (cut (reduced G v fs) v) s (Y .p) fs :=
  ⟨r.support _ _,disc_join (wheel w q.1) (reduced_min w q) r,(reduced_min w q).1.1,
    minimalFlow.of_min q (rim_clean w),sides_once w q⟩

end Xinghan.Joint.Disc
