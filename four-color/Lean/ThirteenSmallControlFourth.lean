import ThirteenSplitResult

/-! 最短表中，一张面不可能还有一个同时邻接三角的可见第四点。 -/

namespace Xinghan.Joint.SmallControl

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split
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


variable {t r : Face V} {s₀ : List (Face V)}

def fourth (G : Graph V) (fs : List (Face V)) (t : Face V) :=
  ∃ i, Seen fs i ∧ G.edge t.1 i ∧ G.edge t.2.1 i ∧ G.edge t.2.2 i

theorem turn_fourth (u : swings t a x y ∨ swings t a y x) :
    fourth G fs t ↔ ∃ b, corner G fs x y b ∧ G.edge a b := by
  unfold fourth corner
  rcases u with (rfl|rfl|rfl)|(rfl|rfl|rfl) <;>
    constructor <;> rintro ⟨b,h⟩ <;> exact ⟨b,by grind only⟩

theorem fourth_closed (w : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs) :
    shut fs Y (fourth (cut G v) fs) := by
  intro t h d x y g
  obtain ⟨xy,a,f,i⟩ := g.at_corner h m.1
  obtain ⟨b,r,e⟩ := (turn_fourth i).mp d
  have ab : a ≠ b := by rintro rfl; exact (cut G v).irr _ e
  constructor
  · apply Classical.byContradiction
    intro k
    rcases net_mem k with p|p
    · exact ab (single_rim w m p f r)
    exact ab (single_rim w m p f.flip r.flip)
  intro t' l k
  obtain ⟨_,c,q,u⟩ := k.at_corner l m.1
  apply (turn_fourth u).mpr
  rcases two_corners w m xy f r q ab with rfl|rfl
  · exact ⟨_,r,e⟩
  exact ⟨_,f,(cut G v).symm e⟩

theorem no_fourth (w : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs)
    (p : CyclicFace fs a x y) (q : corner (cut G v) fs x y b) :
    ¬(cut G v).edge a b := by
  intro e
  obtain ⟨t,h,g⟩ := pick_turn p
  exact (fourth_closed w m).empty m (rim_clean w) _ h
    ((turn_fourth (.inl g)).mpr ⟨_,q,e⟩)

end Xinghan.Joint.SmallControl
