import ThirteenTableCoreCritical

/-! 任意两色的根连通性只依赖表内读数，颜色对和外圈根均可任取。 -/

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

def matchOn (fs : List (Face V)) (c c₀ : V → Color) := ∀ i, Seen fs i → c i = c₀ i

theorem matchOn.root (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (h : matchOn fs c c₀) (m : Seen fs a) (n : Seen fs b) (u t : Color) :
    Link (cut G v).edge c u t a b ↔ Link (cut (reduced G v fs) v).edge c₀ u t a b := by
  have r := depends_on_seen w q m n (K := Two c u t) (J := Two c₀ u t)
    (fun i p => by simp only [Two,h _ p])
  apply r.trans
  rw [walk_iff w q m n]
  constructor
  · apply keep_walk (G := support (cut G v) fs)
    exact fun _ _ e => reduced_edge.mpr ((all_edges w q).mp e.2)
  apply keep_walk (G := cut (reduced G v fs) v)
  exact fun _ _ e => ⟨(reduced_edge.mp e).1,(all_edges w q).mpr (reduced_edge.mp e)⟩

theorem matchOn.switch (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (h : matchOn fs c c₀) (m : Seen fs a) (u t : Color) :
    matchOn fs (Kempe.switchAt (cut G v).edge c u t a)
      (Kempe.switchAt (cut (reduced G v fs) v).edge c₀ u t a) := by
  intro b n
  unfold Kempe.switchAt Kempe.paint
  simp only [h b n,matchOn.root w q h m n u t]

end Xinghan.Joint.TableCore
