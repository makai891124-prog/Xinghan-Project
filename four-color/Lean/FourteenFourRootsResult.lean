import FourteenFourRootsBox

/-! 四根共同见证。允许预先禁止一部分方向或边，只要两端仍能连通，就必经这样一对真实三角面。 -/

namespace Xinghan.Joint.FourRoots

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}
open Xinghan.Joint.StripFlow
open Xinghan.Joint.RootAxis
open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)
variable {g : V → Color}
open Xinghan.Joint.RootCurrent
open Xinghan.Joint.PairMeter (value)
variable {K : V → Prop}

variable {R : V → V → Prop}

theorem any_route (m : sheet G v Y fs) (a : Panel G v Y l tones g)
    (h : ∀ i j, R i j → narrow G v Y fs g i j)
    (r : path R (startAt fs (ac G v Y g) (bd G v Y g) Y)
      (endAt fs (ac G v Y g) (bd G v Y g) Y)) :
    ∃ x y z w, R x y ∧ box G v Y fs g x y z w ∧
      overlap G v Y fs g (Y .q) (Y .s) x y = 1 ∧
      path R (startAt fs (ac G v Y g) (bd G v Y g) Y) x ∧
      path R y (endAt fs (ac G v Y g) (bd G v Y g) Y) := by
  have u (i j) (e : R i j) : arc fs (ac G v Y g) (bd G v Y g) i j := by
    obtain ⟨_,_,t,z,w,f,k,n,s,_⟩ := h _ _ e
    exact ⟨t,⟨_,f,n⟩,⟨_,k,s⟩⟩
  obtain ⟨p,q,s₁,t⟩ := anchor a
  obtain ⟨x,y,d,e,f,l,r,v₁⟩ := PairMeter.mandatory m (regions m g) (cover m _ _ g) p q s₁ t u r
  obtain ⟨z,w,b⟩ := corners m (h _ _ e) l r
  exact ⟨x,y,z,w,e,b,v₁,d,f⟩

theorem four_roots (m : sheet G v Y fs) (a : Panel G v Y l tones g)
    (h : bd G v Y g (Y .t)) :
    ∃ x y z w, box G v Y fs g x y z w ∧ overlap G v Y fs g (Y .q) (Y .s) x y = 1 := by
  obtain ⟨x,y,z,w,_,b,r,_⟩ := any_route m a (fun _ _ e => e) (forced m a h)
  exact ⟨x,y,z,w,b,r⟩

theorem necessary (m : sheet G v Y fs) (a : Panel G v Y l tones g)
    (bad : ¬ DoubleUse G v) : ∃ x y z w, box G v Y fs g x y z w := by
  obtain ⟨x,y,z,w,b,_⟩ := four_roots m a (locations a bad).back
  exact ⟨x,y,z,w,b⟩

end Xinghan.Joint.FourRoots
