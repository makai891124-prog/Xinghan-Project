import ThirteenDiscIntegral

/-! 用共同的底色固定表外名字，使可见读数可以直接作为较小图上五步回返的输入。 -/

namespace Xinghan.Joint.Observed

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc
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

open Xinghan.BitFiber
open Xinghan.Fixed (lanePin Good)

noncomputable def seenColor (fs : List (Face V)) (b d : V → Color) (u : V) :=
  if Seen fs u then d u else b u

theorem focus_at (h : Seen fs a) (c c₀ : V → Color) : seenColor fs c c₀ a = c₀ a :=
  ite_eq_left h

theorem focus_match (fs : List (Face V)) (c c₀ : V → Color) :
    matchOn fs c₀ (seenColor fs c c₀) := fun _ m => (focus_at m _ _).symm

theorem focus_proper (p : Good G v c) (fs : List (Face V)) (c₀ : V → Color) :
    Good (reduced G v fs) v (seenColor fs c₀ c) := by
  intro a b e
  obtain ⟨g,m,n⟩ := reduced_edge.mp e
  rw [focus_at m,focus_at n]
  exact p _ _ g

theorem focus_eq {d : V → Color} (fs : List (Face V)) (c : V → Color) :
    mask (seenColor fs c c₀) = mask (seenColor fs c d) ↔
      ∀ i, Seen fs i → mask c₀ i = mask d i := by
  constructor
  · intro h i m
    have t := congrFun h i
    simpa only [mask,focus_at m] using t
  intro h
  funext i
  by_cases m : Seen fs i
  · simpa only [mask,focus_at m] using h i m
  simp [mask,seenColor,m]

theorem focus_same (r : roster fs s) (h : Same (lanePin Y l) c c₀) (d : V → Color) :
    Same (lanePin Y s) (seenColor fs d c) (seenColor fs d c₀) := by
  rintro i (m|⟨k,e⟩)
  · have n : ¬Seen fs i := fun t => m ((r.2 i).mpr t)
    simp [seenColor,n]
  simp [seenColor,h i (.inr ⟨k,e⟩)]

end Xinghan.Joint.Observed
