import ThirteenFillRimWheel

/-! 三角形条件下的临界图无需先选画法。五轮、面表、可见实边与闭走生成来自同一删心图。 -/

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

theorem wheel_table (h : Critical G s) (pl : Planar G) (t : triangular G s)
    (r : Rim G v l) (g : l.length = 5) :
    ∃ Y fs, Fixed.Wheel G v Y ∧ Surface (cut G v).edge Y fs := by
  obtain ⟨Y,w⟩ := five_order h pl t r g
  obtain ⟨fs,p⟩ := make_surface h.supp (critical_resilient h) w (fun D k _ => t D k)
  exact ⟨_,_,w,p⟩

theorem automatic_geometry (h : Critical G s) (pl : Planar G) (t : triangular G s) :
    ∃ v Y fs, Fixed.Wheel G v Y ∧ Surgery.minimum (cut G v) Y fs ∧
      TriangleSpan (cut G v).edge ∧ ConnectedLinks (cut G v).edge fs ∧
      ∀ a b, Support.touches fs a b ↔ (cut G v).edge a b := by
  obtain ⟨v,m,l,r,g⟩ := planar_low pl G s (selfMinor G) h.supp h.nonempty
  have k := h.min_five (pl G (selfMinor G)).1 m r
  obtain ⟨Y,fs,w,p⟩ := wheel_table h pl t r (by omega)
  obtain ⟨f,ts,q,i,b⟩ := Disc.critical_geometry w p h
  exact ⟨_,_,_,w,q,f,i,b⟩

end Xinghan.Joint.FillRim
