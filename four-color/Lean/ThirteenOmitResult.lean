import ThirteenOmitEdge

/-! 按实边度数和下降，把整数检验限制到任意子图。 -/

namespace Xinghan.Joint.Omit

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

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}
open Xinghan.Joint.Insert
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum neighbors mem_neighbors)

theorem inherited {G : Graph V} {fs : List (functional V)} (u : Supports G s) (p : atlas G fs)
    (inc : ∀ i j, H.edge i j → G.edge i j) : ∃ ts, atlas H ts := by
  by_cases k : ∀ i j, G.edge i j → H.edge i j
  · refine ⟨fs,fun _ m => enlarge k (p.ok _ m),p.load,?_⟩
    intro W w bad
    exact p.find W w fun ⟨ψ,h⟩ => bad ⟨ψ,fun _ _ m => h _ _ (inc _ _ m)⟩
  have diff : ∃ i j, G.edge i j ∧ ¬H.edge i j := by
    apply Classical.byContradiction
    intro t
    exact k fun i j e => Classical.byContradiction fun n => t ⟨i,j,e,n⟩
  obtain ⟨x,y,m,n⟩ := diff
  obtain ⟨rs,q⟩ := delete_one p m
  have sub : ∀ i j, H.edge i j → (skip G x y).edge i j := by
    intro i j e
    exact ⟨inc _ _ e,by rintro ⟨rfl,rfl⟩; contradiction,
      by rintro ⟨rfl,rfl⟩; exact n (H.symm e)⟩
  exact inherited (Eliminate.skip_support u x y) q sub
termination_by degreeSum G.edge s
decreasing_by
  have := degree_drop u m
  omega

end Xinghan.Joint.Omit
