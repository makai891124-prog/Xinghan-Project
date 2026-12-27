import ThirteenEliminateReduce

/-! 整数净次数相等可转成带反向消去对的排列，无需事先假定走法简单。 -/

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


theorem opposite_zeros (p : noLoops E) (q : noLoops D)
    (eq : ∀ a b, flow E a b = flow D a b) :
    ∃ m n, (E ++ m ++ m.map Prod.swap).Perm (D ++ n ++ n.map Prod.swap) := by
  have nl : noLoops (E ++ D.map Prod.swap) := by
    intro a b h
    rcases List.mem_append.mp h with h|h
    · exact p _ _ h
    obtain ⟨⟨x,y⟩,u,g⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    exact Ne.symm (q _ _ u)
  have z (x y : V) : flow (E ++ D.map Prod.swap) x y = 0 := by
    have a := eq x y
    unfold flow at *
    rw [total_append,swap_sum _ (unit_skew _ _),a]
    omega
  obtain ⟨l,m⟩ := matched nl z
  refine ⟨D,l,?_⟩
  rw [List.append_assoc,List.append_assoc D]
  exact (List.Perm.append_left E List.perm_append_comm).trans
    (by rw [←List.append_assoc]; exact (m.append_right D).trans List.perm_append_comm)

theorem ready.generates (h : ready G s a fs)
    (b : degreeSum G.edge s + 2 ≤ 2 * (s.length + fs.length)) :
    generated G ∧ degreeSum G.edge s + 2 = 2 * (s.length + fs.length) := by
  apply h.strip generated _ (fun _ _ _ _ => generated.add_edge) b
  intro H sup c n D t
  exact ⟨[],fun _ m => (List.not_mem_nil m).elim,
    fun x y => (t.tree_zero (c.tree sup n) x y).symm⟩

end Xinghan.Joint.Eliminate
