import ThirteenTableCoreAlign

/-! 每个表外连通块的全部可见接点组成团，沿表外边移动不会改变这个集合。 -/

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

def attached (G : Graph V) (fs : List (Face V)) (x a : V) :=
  Seen fs a ∧ arm G (fun i => ¬Seen fs i) a x

theorem attached.finite (m : Supports G s) (a₀ : attached G fs x a) : a ∈ s := by
  obtain ⟨_,_,e,_⟩ := a₀
  exact (m.2 _ _ e).1

theorem attached.walk (u : attached G fs x a) (t : attached G fs x b) :
    Walk G.edge (hidden fs a b) a b := by
  have step (i : V) (g : attached G fs x i) (h : i = a ∨ i = b) :
      Walk G.edge (hidden fs a b) x i := by
    obtain ⟨_,z,e,p⟩ := g
    exact .step (Fixed.stay_inside p fun _ l k => (l.ends k).elim) (.inr e) fun _ => h
  exact (reverse_walk (step a u (.inl rfl))).append (step b t (.inr rfl))

theorem attached.clique (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (u : attached (cut G v) fs x a) (t : attached (cut G v) fs x b) (ne : a ≠ b) :
    (cut (reduced G v fs) v).edge a b :=
  reduced_edge.mpr ((all_edges w q).mp (hidden_shortcut w q u.1 t.1 ne (u.walk t)))

theorem attached.move (u : attached G fs x a) (e : G.edge x y) (n : ¬Seen fs y) :
    attached G fs y a := by
  obtain ⟨s,z,h,t⟩ := u
  exact ⟨s,z,h,reverse_walk ((reverse_walk t).step (.inl e) n)⟩

theorem attached.equal (e : G.edge x y) (m : ¬Seen fs x) (n : ¬Seen fs y) :
    attached G fs x = attached G fs y :=
  funext fun _ => propext ⟨fun t => t.move e n,fun t => t.move (G.symm e) m⟩

end Xinghan.Joint.TableCore
