import ThirteenFillRimAdd

/-! 固定避开轮心时，只须核对不碰轮心的非分离无弦圈。由此直接构造删心图上的五圈有向面表。 -/

namespace Xinghan.Joint.FillRim

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Surgery Xinghan.Joint.Eliminate
open Xinghan.Shadow (Seat)
open Xinghan.Ten (border)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

def triangularAt (G : Graph V) (s : List V) (v : V) :=
  ∀ D, peripheral G s D → v ∉ nodes D → D.length = 3

theorem fill_all (u : Supports G s) (r : resilient G s) (m : v ∈ s)
    (t : triangularAt G s v) :
    works G (filled (cut G v)) (fun i => i = v) := by
  apply test_at u r m (filled_add _)
  intro D h n
  exact filled_triangle h.closed.choose_spec n (t _ h n)

theorem hub_not_seen (w : Fixed.Wheel G v Y) : avoids (border Y) (fun i => i = v) := by
  intro i h
  have m : i ∈ [Y .p,Y .q,Y .r,Y .s,Y .t] := h
  have e := (w.rim.2 _).mp m
  rintro rfl
  exact G.irr _ e

theorem rim_closed (w : Fixed.Wheel G v Y) : Travel G.edge (Y .p) (Y .p) (border Y) :=
  .next (w.ring .p) (.next (w.ring .q) (.next (w.ring .r)
    (.next (w.ring .s) (.next (w.ring .t) (.here _)))))

theorem make_surface (u : Supports G s) (r : resilient G s) (w : Fixed.Wheel G v Y)
    (t : triangularAt G s v) : ∃ fs, Surface (cut G v).edge Y fs := by
  have m := (u.2 _ _ ((w.rim.2 (Y .p)).mp List.mem_cons_self)).1
  obtain ⟨fs,p,g⟩ := fill_all u r m t _ _ (rim_closed w) (hub_not_seen w)
  exact ⟨fs,by_flow (rim_clean w) p g⟩

end Xinghan.Joint.FillRim
