import ThirteenTableCoreDouble

/-! 若以最小反例为起点，任意最短表会看见全部支撑点，轮心除外。 -/

namespace Xinghan.Joint.TableCore

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk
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


open Xinghan.Kempe (Color flip flip_flip Link Two)
open Xinghan.Boundary (Proper Colorable)
variable {c c₀ c₁ : V → Color} {f : Shadow.Ink → Color} {a₀ b₀ : Color}

theorem critical_visible (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (crit : Critical G s) (i : V) (m : i ∈ s) (h : i ≠ v) : Seen fs i := by
  apply Classical.byContradiction
  intro n
  have v₀ := (crit.supp.2 _ _ (w.spoke .p)).1
  obtain ⟨c,p⟩ := crit.deleted v₀
  obtain ⟨d,k⟩ := crit.deleted m
  have sup : Supports (cut G v) s :=
    ⟨crit.supp.1,fun _ _ e => crit.supp.2 _ _ e.1⟩
  have ex (x) (a : x = v ∨ Seen fs x) : x ≠ i := by
    rintro rfl
    exact a.elim h n
  apply crit.bad (restore_center (c₀ := d) w q sup p ?_)
  exact fun a b e => k _ _ ⟨e.1,ex a e.2.1,ex b e.2.2⟩

theorem critical_edges (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (crit : Critical G s) : touches fs a b ↔ (cut G v).edge a b := by
  rw [all_edges w q]
  refine ⟨And.left,fun e => ?_⟩
  have h := crit.supp.2 _ _ e.1
  exact ⟨e,critical_visible w q crit a h.1 e.2.1,critical_visible w q crit b h.2 e.2.2⟩

theorem critical_links (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (crit : Critical G s) : ConnectedLinks (cut G v).edge fs := by
  rintro z K ⟨a,u,l⟩ ⟨b,t,r⟩
  exact intrinsic_links w q _ K ⟨a,(critical_edges w q crit).mpr u,l⟩
    ⟨b,(critical_edges w q crit).mpr t,r⟩

end Xinghan.Joint.TableCore
