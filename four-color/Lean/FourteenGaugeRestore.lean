import FourteenGaugeLift

/-! 树上没有三角闭路，一份模 k 的边差总能积分。回填有向三角面时，只需检验被剥掉的那一张面。 -/

namespace Xinghan.Joint.Gauge

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Eliminate
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum)


theorem tree_primitive (f : Support.forest G (fun _ => True)) (u : Supports G s)
    (b : skew G k W) : primitive G k W := by
  have h : generated G := fun _ t =>
    ⟨[],fun _ m => (List.not_mem_nil m).elim,fun x y => (t.tree_zero f x y).symm⟩
  have j := h.span.exact (lift_skew s W)
    (fun x y _ e q r => (f x y e trivial trivial (triangle_path q r)).elim)
  obtain ⟨p,r⟩ := j
  refine ⟨p,fun x y e => ?_⟩
  rw [← r x y e]
  exact lift_residue u e b

theorem restore (e : G.edge x y) (f : G.edge y z) (g : G.edge z x)
    (h : k ∣ W x y + W y z + W z x) (sk : skew G k W)
    (p : primitive (skip G x y) k W) : primitive G k W := by
  obtain ⟨r,t⟩ := p
  have l : z ≠ y := by rintro rfl; exact G.irr _ f
  have n : z ≠ x := by rintro rfl; exact G.irr _ g
  have first := t y z ⟨f,fun h => l h.2,fun h => n h.2⟩
  have last := t z x ⟨g,fun h => n h.1,fun h => l h.1⟩
  have a : k ∣ W x y - (r y - r x) := by
    rw [show W x y - (r y - r x) =
      (W x y + W y z + W z x) - (W y z - (r z - r y)) - (W z x - (r x - r z)) by omega]
    exact Int.dvd_sub (Int.dvd_sub h first) last
  refine ⟨r,?_⟩
  intro i j edge
  by_cases u : i = x ∧ j = y
  · rw [u.1,u.2]
    exact a
  by_cases v : i = y ∧ j = x
  · rw [v.1,v.2,show W y x - (r x - r y) = W x y + W y x - (W x y - (r y - r x)) by omega]
    exact Int.dvd_sub (sk _ _ e) a
  exact t i j ⟨edge,u,v⟩

end Xinghan.Joint.Gauge
