import ThirteenBoundaryCoreRead

/-! 把邻点限制在任一沿三角面封闭的连通部分上。若不含外圈边，任意子集的净流仍为零。 -/

namespace Xinghan.Joint.BoundaryCore

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl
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


structure Patch (fs : List (Face V)) (Y : Seat → V) (z : V) (N : V → Prop) : Prop where
  some : ∃ i, N i
  part : ∀ i, N i → touches fs z i
  grow : ∀ {i j}, N i → registered fs i z j → N j
  inside : ∀ i, N i → ¬outer Y z i
  cross : ∀ A : V → Prop, (∃ i, N i ∧ A i) → (∃ i, N i ∧ ¬A i) →
    ∃ i j, A i ∧ ¬A j ∧ registered fs i z j

theorem gate_sum (m : Surface G.edge Y fs) (z : V) (A : V → Prop) :
    out (linkTable fs z) A = ((border Y).map (gate z A)).sum := by
  have rev (a b : V) : gate z A (a,b) = - gate z A (b,a) := by simp only [gate]; omega
  obtain ⟨_,ins,ord⟩ := m
  rw [whole_link,Ten.perm_sum (ord.map _),List.map_append,List.sum_append,List.map_append,
    List.sum_append,Ten.sum_opposite _ rev]
  omega

theorem Patch.zero (p : Patch fs Y z N) (m : Surface G.edge Y fs)
    (sub : ∀ i, A i → N i) : out (linkTable fs z) A = 0 := by
  rw [gate_sum m]
  have f (x y : V) (b : (x,y) ∈ border Y) : gate z A (x,y) = 0 := by
    have r : x = z → ¬A y := fun h a => p.inside _ (sub _ a) (.inl (h ▸ b))
    have s : y = z → ¬A x := fun h a => p.inside _ (sub _ a) (.inr (h ▸ b))
    simp only [gate,unitOf]
    grind only
  simp only [border,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    f (Y .p) (Y .q) (by simp [border]), f (Y .q) (Y .r) (by simp [border]),
    f (Y .r) (Y .s) (by simp [border]), f (Y .s) (Y .t) (by simp [border]),
    f (Y .t) (Y .p) (by simp [border]), Int.add_zero]

end Xinghan.Joint.BoundaryCore
