import ThirteenEliminateJoined

/-! 不需预先选择树。若连通图只有点数减一条边，每个整数环流都为零。 -/

namespace Xinghan.Joint.Eliminate

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore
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


def circulationOn (G : Graph V) (D : List (Edge V)) :=
  (∀ K, out D K = 0) ∧ ∀ x y, flow D x y ≠ 0 → G.edge x y

theorem joined.tree (p : joined G s a) (sup : Supports G s)
    (small : degreeSum G.edge s + 2 ≤ 2 * s.length) :
    Support.forest G (fun _ => True) := by
  intro x y e _ _ r
  have := (p.omit_edge r).min_edges (skip_support sup x y)
  have := degree_drop sup e
  omega

theorem circulationOn.tree_zero (q : circulationOn G D)
    (p : Support.forest G (fun _ => True)) (x y : V) : flow D x y = 0 := by
  apply Classical.byContradiction
  intro n
  let K := fun i => Walk (skip G x y).edge (fun _ => True) x i
  have on : K x := .start trivial
  have off : ¬K y := p x y (q.2 _ _ n) trivial trivial
  have r : out D K = flow D x y := by
    apply out_single on off
    intro i j f g h
    by_cases e : i = x ∧ j = y
    · exact e
    have t : ¬(i = y ∧ j = x) := fun k => g (k.2.symm ▸ on)
    exact (g (f.step (.inl ⟨q.2 _ _ h,e,t⟩) trivial)).elim
  exact n (r.symm.trans (q.1 K))

end Xinghan.Joint.Eliminate
