import ThirteenTableCoreRounds

/-! 面表本身给出无重复支撑，缩小到这些点后，整张表仍最短且所有邻点按面相连。 -/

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

def roster (fs : List (Face V)) (s : List V) := s.Nodup ∧ ∀ i, i ∈ s ↔ Seen fs i

theorem roster_exists (fs : List (Face V)) : ∃ s, roster fs s := by
  obtain ⟨s,nd,h⟩ := SeamCount.distinct_list (fs.flatMap fun t => [t.1,t.2.1,t.2.2])
  refine ⟨s,nd,?_⟩
  intro i
  rw [h,List.mem_flatMap]
  constructor
  · rintro ⟨t,m,k⟩
    apply seen_of_part m
    simpa [has] using k
  intro k
  obtain ⟨t,m,u⟩ := part_of_seen k
  exact ⟨t,m,by simpa [has] using u⟩

theorem roster.support (h : roster fs s) (G : Graph V) (v : V) :
    Supports (cut (reduced G v fs) v) s :=
  ⟨h.1,fun _ _ e => ⟨(h.2 _).mpr (reduced_edge.mp e).2.1,(h.2 _).mpr (reduced_edge.mp e).2.2⟩⟩

theorem reduced_links (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs) :
    ConnectedLinks (cut (reduced G v fs) v).edge fs := by
  rintro z K ⟨a,u,l⟩ ⟨b,t,r⟩
  exact intrinsic_links w q _ K ⟨a,(all_edges w q).mpr (reduced_edge.mp u),l⟩
    ⟨b,(all_edges w q).mpr (reduced_edge.mp t),r⟩

theorem reduced_min (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs) :
    Surgery.minimum (cut (reduced G v fs) v) Y fs := by
  have t {a b} (h : touches fs a b) := reduced_edge.mpr ((all_edges w q).mp h)
  refine ⟨⟨?_,q.1.2⟩,?_⟩
  · rintro ⟨a,b,c⟩ h
    have k : CyclicFace fs a b c := .inl h
    exact ⟨t (cyclic_edge k),t (cyclic_edge (cyclic_next k)),
      t (cyclic_edge (cyclic_next (cyclic_next k)))⟩
  intro ts g
  apply q.2
  refine ⟨?_,g.2⟩
  intro i m
  obtain ⟨u,l,k⟩ := g.1 i m
  exact ⟨(reduced_edge.mp u).1,(reduced_edge.mp l).1,(reduced_edge.mp k).1⟩

end Xinghan.Joint.TableCore
