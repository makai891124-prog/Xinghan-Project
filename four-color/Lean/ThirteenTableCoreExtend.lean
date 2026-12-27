import ThirteenTableCoreAdjust

/-! 只需原删心图有一份底色，即可把表内任意合法着色逐块延回原删心图。 -/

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

theorem extend_proper (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (sup : Supports (cut G v) s) (p : Proper (cut G v).edge c)
    (r : Proper (cut (reduced G v fs) v).edge c₀) :
    Proper (cut G v).edge (extend (cut G v) fs c c₀) := by
  have spec := adjust_spec w q sup p r
  have out {a b : V} (e : (cut G v).edge a b) (n : ¬Seen fs a) (m : Seen fs b) :
      extend (cut G v) fs c c₀ a ≠ extend (cut G v) fs c c₀ b := by
    have u : attached (cut G v) fs a b := ⟨m,a,(cut G v).symm e,.start n⟩
    rw [keep_color _ _ _ m,←(spec a).2 _ u,extend,ite_eq_right n]
    exact fun h => p _ _ e ((spec a).1 _ _ h)
  intro x y e
  by_cases h : Seen fs x
  · by_cases l : Seen fs y
    · rw [keep_color _ _ _ h,keep_color _ _ _ l]
      exact r _ _ (reduced_edge.mpr ⟨e,h,l⟩)
    exact Ne.symm (out ((cut G v).symm e) l h)
  by_cases l : Seen fs y
  · exact out e h l
  rw [extend,ite_eq_right h,extend,ite_eq_right l,attached.equal e h l]
  exact fun g => p _ _ e ((spec y).1 _ _ g)

theorem restrict_proper (p : Proper (cut G v).edge c) (fs : List (Face V)) :
    Proper (cut (reduced G v fs) v).edge c :=
  fun _ _ e => p _ _ (reduced_edge.mp e).1

end Xinghan.Joint.TableCore
