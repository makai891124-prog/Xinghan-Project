import ThirteenTableCoreExtend

/-! 不改变轮圈读数地延拓着色，得到五邻双重复用的双向等价。 -/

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

theorem double_exact (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (sup : Supports (cut G v) s) (p : Proper (cut G v).edge c) :
    DoubleUse G v ↔ DoubleUse (reduced G v fs) v := by
  have link {i} (e : G.edge v i) : (reduced G v fs).edge v i :=
    ⟨e,.inl rfl,.inr (spokes w q.1 e)⟩
  constructor
  · rintro ⟨d,a,b,x,y,m,u,r,g,h,n⟩
    exact ⟨d,a,b,x,y,restrict_proper m fs,link u,link r,link g,link h,n⟩
  rintro ⟨d,a,b,x,y,m,u,r,g,h,ab,xy,xa,ya,aa,xx⟩
  refine ⟨_,a,b,x,y,extend_proper w q sup p m,u.1,r.1,g.1,h.1,ab,xy,xa,ya,?_,?_⟩
  · rwa [keep_color _ _ _ (spokes w q.1 u.1),keep_color _ _ _ (spokes w q.1 r.1)]
  rwa [keep_color _ _ _ (spokes w q.1 g.1),keep_color _ _ _ (spokes w q.1 h.1)]

theorem restore_center (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (sup : Supports (cut G v) s) (p : Proper (cut G v).edge c)
    (r : Proper (reduced G v fs).edge c₀) : Colorable G.edge := by
  have t : Proper (cut (reduced G v fs) v).edge c₀ := fun _ _ e => r _ _ e.1
  apply restore (extend_proper w q sup p t) (k := c₀ v)
  intro a e
  rw [keep_color _ _ _ (spokes w q.1 e)]
  exact Ne.symm (r _ _ ⟨e,.inl rfl,.inr (spokes w q.1 e)⟩)

end Xinghan.Joint.TableCore
