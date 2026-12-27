import ThirteenLinkageSurface

/-! 两侧第三点一内一外时，余边有一个净单位。 -/

namespace Xinghan.Joint.Visible

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage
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


theorem directed (w : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs)
    (h : CyclicFace fs u a b) (r : corner (cut G v) fs a b d)
    (on : J u) (off : ¬J d) (i : ¬J a) (j : ¬J b) :
    0 < flow (Interface.trace fs J) a b := by
  have ne : u ≠ d := fun e => off (e ▸ on)
  have n := second_seen w m h r ne
  apply forward_pos (mem_belt.mpr ⟨_,h,on,trivial,i,j⟩)
  intro e
  obtain ⟨y,t,k,_⟩ := mem_belt.mp e
  exact off ((one_third w m t n) ▸ k)

theorem charged (w : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs)
    (h : registered fs u a b) (r : registered fs d a b)
    (on : J u) (off : ¬J d) (i : ¬J a) (j : ¬J b) :
    flow (Interface.trace fs J) a b ≠ 0 := by
  rcases h with l|l
  · exact Int.ne_of_gt (directed w m l (r.at_corner m.1) on off i j)
  have := directed w m l (r.at_corner m.1).flip on off j i
  have := flow_skew (Interface.trace fs J) a b
  omega

def sideAt (fs : List (Face V)) (J : V → Prop) (z y : V) :=
  J y ∨ ∃ u, J u ∧ registered fs u z y

theorem turn (t : registered fs x z y) : registered fs y z x := by
  rcases t with m|m
  · exact .inr (cyclic_next (cyclic_next m))
  exact .inl (cyclic_next m)

theorem transition (w : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs)
    (conn : ConnectedLinks (Support.touches fs) fs) (off : ¬J z)
    (u₀ : J u) (u₁ : Support.touches fs z u)
    (e : ¬sideAt fs J z a) (a₁ : Support.touches fs z a) :
    ∃ y, flow (Interface.trace fs J) z y ≠ 0 := by
  obtain ⟨y,b,k,l,r⟩ := conn z (sideAt fs J z) ⟨u,u₁,.inl u₀⟩ ⟨a,a₁,e⟩
  have g : ¬J y := fun v => l (.inr ⟨y,v,r⟩)
  obtain ⟨d,p,q⟩ := k.resolve_left g
  exact ⟨y,charged w m q (turn r) p (fun h => l (.inl h)) off g⟩

end Xinghan.Joint.Visible
