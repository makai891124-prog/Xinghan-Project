import ThirteenFillRimUpper

/-! 每个邻点恰好与另外两个邻点相接。固定其中一个邻点后，允许预先排除任意一个候选位置。 -/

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

def twoAround (G : Graph V) (v : V) :=
  ∀ a, G.edge v a → ∃ b c, b ≠ c ∧ G.edge v b ∧ G.edge v c ∧
    G.edge a b ∧ G.edge a c ∧ ∀ y, G.edge v y → G.edge a y → y = b ∨ y = c

theorem exactly_two (h : Critical G s) (pl : Planar G) (t : triangular G s)
    (r : Rim G v l) (g : 3 ≤ l.length) : twoAround G v := by
  intro a m
  obtain ⟨b,d,e,_⟩ := pick_third r g a a
  have z : b ≠ v := by rintro rfl; exact G.irr _ d
  have k := critical_resilient h
  obtain ⟨c,i,j,_⟩ := common_other h.supp k t r g m (h.supp.2 _ _ d).2 z e
  have w : c ≠ v := by rintro rfl; exact G.irr _ i
  have u : c ≠ a := by rintro rfl; exact G.irr _ j
  obtain ⟨b₁,y,z₁,d₁⟩ := common_other h.supp k t r g m (h.supp.2 _ _ i).2 w u
  exact ⟨_,_,d₁,y,i,z₁,j,fun _ he hx => no_third h pl m y i he z₁ j hx d₁⟩

theorem twoAround.other (t : twoAround G v) (m : G.edge v a) (i : V) :
    ∃ b, G.edge v b ∧ G.edge a b ∧ b ≠ i := by
  obtain ⟨b,c,h,p,q,r,y,_⟩ := t a m
  by_cases e : b = i
  · subst i
    exact ⟨c,q,y,h.symm⟩
  exact ⟨b,p,r,e⟩

end Xinghan.Joint.FillRim
