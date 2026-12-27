import ThirteenTableCoreAttach

/-! 只依赖接点集合选择颜色对换。两个表外顶点共用同一组接点时，必用同一张换色表。 -/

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

def agrees (c c₀ : V → Color) (A : V → Prop) (f : Color → Color) :=
  (∀ x y, f x = f y → x = y) ∧ ∀ i, A i → f (c i) = c₀ i

noncomputable def adjust (c c₀ : V → Color) (A : V → Prop) :=
  if h : ∃ f, agrees c c₀ A f then choose h else id

theorem adjust_spec (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (sup : Supports (cut G v) s) (p : Proper (cut G v).edge c)
    (r : Proper (cut (reduced G v fs) v).edge c₀) (x : V) :
    agrees c c₀ (attached (cut G v) fs x) (adjust c c₀ (attached (cut G v) fs x)) := by
  let A := attached (cut G v) fs x
  have u : faithful c A := fun _ _ l m ne => p _ _
    (reduced_edge.mp (attached.clique w q l m ne)).1
  have t : faithful c₀ A := fun _ _ l m ne => r _ _ (attached.clique w q l m ne)
  obtain ⟨f,j,g⟩ := align_part u t s
  have b : ∃ d, agrees c c₀ A d := ⟨f,j,fun i k => g i (attached.finite sup k) k⟩
  rw [adjust,dite_eq_left b]
  exact choose_spec b

noncomputable def extend (G : Graph V) (fs : List (Face V)) (c c₀ : V → Color)
    (i : V) : Color := if Seen fs i then c₀ i else adjust c c₀ (attached G fs i) (c i)

theorem keep_color (G : Graph V) (c c₀ : V → Color) (m : Seen fs x) :
    extend G fs c c₀ x = c₀ x := by simp [extend,m]

end Xinghan.Joint.TableCore
