import ThirteenFillRimBank

/-! 在保留的一侧临时补上两个分离点之间的边。这条边由另一侧的实路径收缩而来。 -/

namespace Xinghan.Joint.FillRim

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Surgery Xinghan.Joint.Eliminate
open Xinghan.Shadow (Seat)
open Xinghan.Ten (border)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

def addEdge (G : Graph V) (a b : V) : Graph V where
  edge i j := G.edge i j ∨ (i ≠ j ∧ (i = a ∨ i = b) ∧ (j = a ∨ j = b))
  symm e := e.elim (fun t => .inl (G.symm t))
    (fun t => .inr ⟨t.1.symm,t.2.2,t.2.1⟩)
  irr i e := e.elim (G.irr i) (fun g => g.1 rfl)

theorem add_support (h : Supports G s) (m : a ∈ s) (n : b ∈ s) : Supports (addEdge G a b) s :=
  ⟨h.1,by
    intro i j e
    rcases e with k|⟨_,l,r⟩
    · exact h.2 _ _ k
    grind only⟩

theorem side_minor (path : Walk G.edge (road G a b x) a b)
    (off : ¬road G a b x y)
    (dis : ∀ i, S i → ¬basin G a b x i) :
    Minor G (partGraph (addEdge G a b) S) := by
  by_cases k : a = b
  · exact .sub (by
      rintro i j ⟨e,_,_⟩
      rcases e with t|⟨_,_,_⟩
      · exact t
      grind only)
  have r := avoid_to_cut (v := y) path (fun _ m l => off (l ▸ m))
  obtain ⟨H,h,e,s⟩ := promote r k (by rintro rfl; exact off (.inr (.inl rfl)))
  refine .trans h (.sub ?_)
  have g (i) (m : S i) : ¬road G a b x i ∨ i = a ∨ i = b ∨ i = y := by
    have := dis _ m
    unfold road
    grind only
  rintro i j ⟨u,v,w⟩
  rcases u with u|⟨ne,f,l⟩
  · exact s _ _ (g _ v) (g _ w) u
  have := H.symm e
  grind only

theorem side_coloring (h : Critical G s) (m : a ∈ s) (n : b ∈ s)
    (path : Walk G.edge (road G a b x) a b)
    (off : ¬road G a b x y) (dis : ∀ i, S i → ¬basin G a b x i)
    (g : x ∈ s) (r : ¬S x) : Boundary.Colorable (partGraph (addEdge G a b) S).edge := by
  apply h.smaller _ (s.erase x) (side_minor path off dis) (part_support (add_support h.supp m n) r)
  rw [List.length_erase_of_mem g]
  have := List.length_pos_of_mem g
  omega

end Xinghan.Joint.FillRim
