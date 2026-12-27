import ThirteenMeetingsCorner

/-! 两张不同的候选面若共享一条边，除该边的两个端点以外再无公共点。 -/

namespace Xinghan.Joint.Meetings

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

theorem share_edge (h : circuit G D) (m : meeting D x y) :
    along D x ∧ along D y ∧ G.edge x y := by
  have f := h.closed.choose_spec
  rcases m with e|e
  · exact ⟨at_source e,arrived f e,Eliminate.travel_uses f _ _ e⟩
  exact ⟨arrived f e,at_source e,G.symm (Eliminate.travel_uses f _ _ e)⟩

theorem common_ends (u : Supports G s) (pl : Planar G) (g : broad G s)
    (h : peripheral G s D) (l : peripheral G s E) (ne : along D ≠ along E)
    (m : meeting D x y) (n : meeting E x y)
    (t : along D i) (w : along E i) : i = x ∨ i = y := by
  obtain ⟨a,b,e⟩ := share_edge h.tocircuit m
  obtain ⟨c,d,_⟩ := share_edge l.tocircuit n
  have x₀ : common D (along E) x := ⟨a,c⟩
  have y₀ : common D (along E) y := ⟨b,d⟩
  have r := intersection u pl h (other_ring l) x₀ (b := i) ⟨t,w⟩
  clear t w
  induction r with
  | start => exact .inl rfl
  | @step a b _ k z ih =>
    rcases ih with rfl|rfl
    · exact .inr (Classical.byContradiction fun f =>
        ne (same_of_corner u pl g h l x₀ z y₀ (undirect k) e f))
    exact .inl (Classical.byContradiction fun f =>
      ne (same_of_corner u pl g h l y₀ z x₀ (undirect k) (G.symm e) f))

end Xinghan.Joint.Meetings
