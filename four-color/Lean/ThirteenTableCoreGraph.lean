import ThirteenLiftWalkVisible

/-! 保留最短表及轮心。轮圈、平面性和全部可见边均由原图继承。 -/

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

def reduced (G : Graph V) (v : V) (fs : List (Face V)) : Graph V where
  edge a b := G.edge a b ∧ (a = v ∨ Seen fs a) ∧ (b = v ∨ Seen fs b)
  symm h := ⟨G.symm h.1,h.2.2,h.2.1⟩
  irr a h := G.irr a h.1

theorem reduced_minor (G : Graph V) (v : V) (fs : List (Face V)) :
    Minor G (reduced G v fs) := .sub fun _ _ e => e.1

theorem spokes (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs)
    (e : G.edge v a) : Seen fs a := by
  have t := (w.rim.2 a).mpr e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl <;> apply see_seat w m

theorem wheel (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs) :
    Fixed.Wheel (reduced G v fs) v Y where
  planar := planarMinor w.planar (reduced_minor _ _ _)
  rim := ⟨w.rim.1,fun i => (w.rim.2 i).trans
    ⟨fun e => ⟨e,.inl rfl,.inr (spokes w m e)⟩,fun e => e.1⟩⟩
  ring i := ⟨w.ring i,.inr (see_seat w m i),.inr (see_seat w m _)⟩

theorem reduced_edge :
    (cut (reduced G v fs) v).edge a b ↔ (cut G v).edge a b ∧ Seen fs a ∧ Seen fs b :=
  ⟨fun e => ⟨⟨e.1.1,e.2⟩,e.1.2.1.resolve_left e.2.1,e.1.2.2.resolve_left e.2.2⟩,
    fun e => ⟨⟨e.1.1,.inr e.2.1,.inr e.2.2⟩,e.1.2⟩⟩

end Xinghan.Joint.TableCore
