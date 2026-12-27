import ThirteenBoundaryCoreEnter

/-! 从表内远点出发，避开任意两名邻点再首次抵达邻点集。三条路可以复用。 -/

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


theorem another_arm (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (patch : Patch fs Y z N) (n : Seen fs a)
    (r : beyond N z a) (u : N x) (t : N y) :
    ∃ i, N i ∧ i ≠ x ∧ i ≠ y ∧ arm G (beyond N z) i a := by
  obtain ⟨d,td,dx,dy⟩ := third_point w q patch x y
  have u₀ := adjacent_table (patch.part _ u) q.1
  have t₀ := adjacent_table (patch.part _ t) q.1
  have dz : d ≠ z := by rintro rfl; exact (cut G v).irr _ (adjacent_table (patch.part _ td) q.1)
  have p := hub_after_three w q u₀ t₀ n
    ⟨r.1,fun e => r.2 (e.symm ▸ u),fun e => r.2 (e.symm ▸ t)⟩
  have l := hub_after_three w q u₀ t₀ (touched_seen (touched_flip (patch.part _ td))) ⟨dz,dx,dy⟩
  exact enter ((reverse_walk p).append l) r td

theorem arms_three (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (patch : Patch fs Y z N) (n : Seen fs a) (r : beyond N z a) :
    ∃ x y d, N x ∧ N y ∧ N d ∧
      x ≠ y ∧ x ≠ d ∧ y ≠ d ∧ arm G (beyond N z) x a ∧
        arm G (beyond N z) y a ∧ arm G (beyond N z) d a := by
  obtain ⟨b,u,_⟩ := third_point w q patch z z
  obtain ⟨x,s,_,_,p⟩ := another_arm w q patch n r u u
  obtain ⟨y,t,yx,_,h⟩ := another_arm w q patch n r s s
  obtain ⟨d,l,dx,dy,k⟩ := another_arm w q patch n r s t
  exact ⟨x,y,d,s,t,l,yx.symm,dx.symm,dy.symm,p,h,k⟩

end Xinghan.Joint.BoundaryCore
