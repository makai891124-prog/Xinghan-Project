import ThirteenFillRimOther

/-! 由禁子式定义排除三个共同邻点。三个三角形的外部各自连通，会给出此前已排除的三条路径。 -/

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

open Xinghan.Joint.Crossing

theorem no_third (h : Critical G s) (pl : Planar G) (xy : G.edge x y)
    (xa : G.edge x a) (xb : G.edge x b) (xc : G.edge x c)
    (ya : G.edge y a) (yb : G.edge y b) (yc : G.edge y c) (ab : a ≠ b) :
    c = a ∨ c = b := by
  apply Classical.byContradiction
  intro bad
  have ac : a ≠ c := fun e => bad (.inl e.symm)
  have bc : b ≠ c := fun e => bad (.inr e.symm)
  have away {u v w} (xu : G.edge x u) (xv : G.edge x v) (xw : G.edge x w)
      (yu : G.edge y u) (yv : G.edge y v) (yw : G.edge y w)
      (uw : u ≠ w) (vw : v ≠ w) : Walk G.edge (avoid3 x y w) u v := by
    let K := fun i => i = x ∨ i = y ∨ i = w
    have cl : ∀ i j, K i → K j → i ≠ j → G.edge i j := by
      have := G.symm xy
      have := G.symm xw
      have := G.symm yw
      unfold K
      grind only
    have nx {i} (p : G.edge x i) (q : G.edge y i) (n : i ≠ w) : ¬K i := by
      rintro (rfl|rfl|f)
      · exact G.irr _ p
      · exact G.irr _ q
      exact n f
    have t := h.avoiding_clique cl (h.supp.2 _ _ xu).2 (h.supp.2 _ _ xv).2
      (nx xu yu uw) (nx xv yv vw)
    exact Fixed.stay_inside t (fun _ m =>
      ⟨fun e => m.ends (.inl e),fun e => m.ends (.inr (.inl e)),fun e => m.ends (.inr (.inr e))⟩)
  exact three_paths_forbidden pl xy xa xb xc ya yb yc ab ac bc
    (away xa xb xc ya yb yc ac bc) (away xb xc xa yb yc ya ab.symm ac.symm)
    (away xa xc xb ya yc yb ab bc.symm)

end Xinghan.Joint.FillRim
