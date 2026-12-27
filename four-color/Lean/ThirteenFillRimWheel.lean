import ThirteenFillRimEnds

/-! 由五邻点的真实相接关系选取循环次序，并在同一张图上同时得到五轮和有向面表。 -/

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

theorem make_wheel (pl : Planar G) (r : Rim G v [a,b,c,d,e])
    (p : G.edge a b) (q : G.edge b c) (f : G.edge c d)
    (m : G.edge d e) (n : G.edge e a) : ∃ Y, Fixed.Wheel G v Y := by
  let Y : Seat → V
    | .p => a
    | .q => b
    | .r => c
    | .s => d
    | .t => e
  refine ⟨Y,pl,r,?_⟩
  intro i
  cases i
  · exact p
  · exact q
  · exact f
  · exact m
  exact n

theorem rim_perm (r : Rim G v s) (k : s.Perm l) : Rim G v l :=
  ⟨k.nodup_iff.mp r.1,fun i => k.mem_iff.symm.trans (r.2 i)⟩

theorem five_order (h : Critical G s) (pl : Planar G) (t : triangular G s)
    (r : Rim G v l) (g : l.length = 5) : ∃ Y, Fixed.Wheel G v Y := by
  have e := exactly_two h pl t r (by omega)
  obtain ⟨a,b,c,d,o,k,p,q,_⟩ := arrange e r g
  have f := rim_perm r k
  obtain ⟨z,w|w⟩ := ends h pl e f p q
  · have u : Rim G v [a,b,d,o,c] :=
      rim_perm f (((List.perm_middle (a := c) (l₁ := [d,o]) (l₂ := [])).symm.cons b).cons a)
    exact make_wheel pl u p (G.symm w.1) z w.2 (G.symm q)
  have i : Rim G v [a,c,b,d,o] := rim_perm f ((List.Perm.swap _ _ _).cons a)
  have u : Rim G v [a,c,d,o,b] :=
    rim_perm i (((List.perm_middle (a := b) (l₁ := [d,o]) (l₂ := [])).symm.cons c).cons a)
  exact make_wheel pl u q (G.symm w.1) z w.2 (G.symm p)

end Xinghan.Joint.FillRim
