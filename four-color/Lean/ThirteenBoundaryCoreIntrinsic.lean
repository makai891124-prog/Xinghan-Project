import ThirteenBoundaryCoreLinked

/-! 连通性由平面性和最小性给出。若有两段，至少一段不碰外圈边，另一段会从背面直接碰到中心。 -/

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


theorem closed_fills (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : touches fs z a) (h : A a)
    (closed : ∀ i j, A i → registered fs i z j → A j)
    (away : ∀ i, A i → ¬outer Y z i) (r : touches fs z b) : A b := by
  obtain ⟨p,l⟩ := linked.patch m h closed away
  apply Classical.byContradiction
  intro n
  have e := adjacent_table r q.1
  have g : beyond (linked fs z a) z b :=
    ⟨by rintro rfl; exact (cut G v).irr _ e, n ∘ l b⟩
  exact no_back_door w q p (touched_seen (touched_flip r)) g
    ⟨b,e.1,.start g⟩

theorem intrinsic_links (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs) :
    ConnectedLinks (touches fs) fs := by
  rintro z A ⟨a,m,h⟩ ⟨b,r,n⟩
  apply Classical.byContradiction
  intro bad
  have c (i j : V) (u : A i) (p : registered fs i z j) : A j :=
    Classical.byContradiction fun t => bad ⟨i,j,u,t,p⟩
  have d (i j : V) (u : ¬A i) (p : registered fs i z j) : ¬A j :=
    fun k => u (c j i k (turn p))
  by_cases g : ∃ i, outer Y z i ∧ A i
  · obtain ⟨i,f,l⟩ := g
    have z₀ : out (linkTable fs z) A = 0 := by
      apply Classical.byContradiction
      intro t
      obtain ⟨u,v,p,q₀,e⟩ := out_nonzero t
      exact q₀ (c u v p (swap_read.mpr ((read_nonzero w q).mpr e)))
    exact closed_fills (A := fun i => ¬A i) w q r n d
      (fun _ x y => separated_flow w q.1 f y l x z₀) m h
  exact n (closed_fills w q m h c (fun _ l k => g ⟨_,k,l⟩) r)

end Xinghan.Joint.BoundaryCore
