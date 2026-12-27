import ThirteenBoundaryCoreFold

/-! 中央点与远处可见点之间的任何路都必须经过面表中的一名邻点。 -/

namespace Xinghan.Joint.BoundaryCore

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl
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


theorem no_back_door (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (patch : Patch fs Y z N) (n : Seen fs a) (r : beyond N z a)
    (h : arm G (beyond N z) z a) : False := by
  obtain ⟨x,y,d,tx,ty,td,xy,xd,yd,p,l,k⟩ := arms_three w q patch n r
  obtain ⟨H,A,b,t,az,ax,ay,ad⟩ := four_arms h p l k
  have nz : ¬beyond N z z := fun u => u.1 rfl
  have miss {i} (u : N i) : ¬beyond N z i := fun g => g.2 u
  have edge {i} (u : N i) : H.edge z i :=
    b.outer _ _ (nz ∘ t _) (miss u ∘ t _) (adjacent_table (patch.part _ u) q.1).1
  have arc {i j g} (u : N i) (s : N j) (ig : i ≠ g) (jg : j ≠ g) :
      Walk H.edge (avoid3 a z g) i j := by
    have f := around_neighbor w q patch u s ig jg
    have f' := outside_walk f b (fun _ c => miss c.1 ∘ t _)
    apply Fixed.stay_inside f'
    intro x e
    have l := e.ends.1
    exact ⟨fun eq => miss l (eq.symm ▸ t a b.root),
      fun eq => (cut G v).irr z (adjacent_table (patch.part z (eq ▸ l)) q.1),e.ends.2⟩
  exact three_paths_forbidden (G := H) (fun J u => w.planar J (b.minor.trans u))
    (az nz) (ax (miss tx)) (ay (miss ty)) (ad (miss td)) (edge tx) (edge ty) (edge td)
    xy xd yd (arc tx ty xd yd) (arc ty td xy.symm xd.symm) (arc tx td xy yd.symm)

end Xinghan.Joint.BoundaryCore
