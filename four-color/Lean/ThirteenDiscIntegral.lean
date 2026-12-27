import ThirteenDiscStart

/-! 从五圈和平面性推出表内的整数生成，顺便得到精确点边面公式。 -/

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


theorem disc_integral (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (r : roster fs s) :
    generated (cut (reduced G v fs) v) ∧
      degreeSum (cut (reduced G v fs) v).edge s + 16 = 6 * s.length ∧
      fs.length + 7 = 2 * s.length := by
  have h := prepared w q r
  have u := side_budget w q r
  have t := disc_bound w q.1 r
  obtain ⟨g,k⟩ := h.generates (by omega)
  exact ⟨g,by omega,by omega⟩

theorem disc_span (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs) :
    TriangleSpan (cut (reduced G v fs) v).edge := by
  obtain ⟨_,r⟩ := roster_exists fs
  exact (disc_integral w q r).1.span

theorem span_congr (same : ∀ a b, G.edge a b ↔ H.edge a b)
    (t : TriangleSpan H.edge) : TriangleSpan G.edge := by
  have h : G.edge = H.edge := funext fun _ => funext fun _ => propext (same _ _)
  rwa [h]

theorem critical_span (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (crit : Critical G s) : TriangleSpan (cut G v).edge := by
  apply span_congr _ (disc_span w q)
  intro a b
  rw [reduced_edge,←all_edges w q,critical_edges w q crit]

theorem critical_geometry (w : Fixed.Wheel G v Y) (surf : Surface (cut G v).edge Y fs)
    (crit : Critical G s) :
    TriangleSpan (cut G v).edge ∧
      ∃ ts, Surgery.minimum (cut G v) Y ts ∧ ConnectedLinks (cut G v).edge ts ∧
        ∀ a b, touches ts a b ↔ (cut G v).edge a b := by
  obtain ⟨ts,q⟩ := minimize surf
  exact ⟨critical_span w q crit,ts,q,critical_links w q crit,
    fun _ _ => critical_edges w q crit⟩

end Xinghan.Joint.Disc
