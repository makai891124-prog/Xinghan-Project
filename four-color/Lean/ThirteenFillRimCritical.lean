import ThirteenFillRimPiece

/-! 临界图避开任意两点仍连通。分别着色临时补边的两个较小子式，再沿这条公共边对齐颜色。 -/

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

theorem critical_resilient (h : Critical G s) : resilient G s := by
  intro a b x y m n xa xb ya yb
  apply Classical.byContradiction
  intro gap
  have g : ¬basin G a b x y := gap
  have k : ¬basin G a b y x := fun p => g (reverse_walk p)
  obtain ⟨u,v,p⟩ := bank_road h m n xa xb ya yb g
  obtain ⟨_,_,l⟩ := bank_road h n m ya yb xa xb k
  let L := road G a b x
  let R := fun i => ¬basin G a b x i
  have fy : ¬L y := fun f => f.elim g (fun z => z.elim ya yb)
  have fx : ¬road G a b y x := fun f => f.elim k (fun z => z.elim xa xb)
  have rx : ¬R x := fun f => f (.start ⟨xa,xb⟩)
  let G₀ := addEdge G a b
  have left : Boundary.Colorable (partGraph G₀ L).edge := by
    apply side_coloring h u v l fx _ n fy
    rintro i (f|e) y₀
    · exact g (f.append (reverse_walk y₀))
    exact e.elim y₀.ends.1 y₀.ends.2
  have right : Boundary.Colorable (partGraph G₀ R).edge :=
    side_coloring h u v p fy (fun _ t => t) m rx
  let K := Boundary.Seam (partGraph G₀ L).edge (partGraph G₀ R).edge
  have both (i) (d : K i) : L i ∧ R i ∧ (i = a ∨ i = b) := by
    have w := active_part d.1
    have z := active_part d.2
    exact ⟨w,z,w.resolve_left z⟩
  have cl (i j) (d : K i) (e : K j) (ne : i ≠ j) :
      (partGraph G₀ L).edge i j ∧ (partGraph G₀ R).edge i j := by
    obtain ⟨h₁,h₂,h₃⟩ := both _ d
    obtain ⟨k₁,k₂,k₃⟩ := both _ e
    have t : G₀.edge i j := .inr ⟨ne,h₃,k₃⟩
    exact ⟨⟨t,h₁,k₁⟩,t,h₂,k₂⟩
  obtain ⟨f,c⟩ := (Boundary.clique_iff cl).mpr ⟨left,right⟩
  have step {i j} (t : basin G a b x i) (e : G.edge i j) : L j := by
    by_cases z : j = a ∨ j = b
    · exact .inr z
    exact .inl (.step t (.inl e) (not_or.mp z))
  apply h.bad
  refine ⟨f,fun i j e => c i j ?_⟩
  by_cases r : basin G a b x i
  · exact .inl ⟨.inl e,.inl r,step r e⟩
  by_cases t : basin G a b x j
  · exact .inl ⟨.inl e,step t (G.symm e),.inl t⟩
  exact .inr ⟨.inl e,r,t⟩

end Xinghan.Joint.FillRim
