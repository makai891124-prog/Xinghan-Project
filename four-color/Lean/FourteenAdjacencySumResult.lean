import FourteenAdjacencySumEdges

/-! 在工程的有限支撑图上，权和严格为正与双重复用等价。对任意换序或换向的边表均成立。 -/

namespace Xinghan.Joint.AdjacencySum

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum


theorem once (nd : s.Nodup) (G : Graph V) : simple (edges G s) := by
  induction s with
  | nil => simp [simple,edges]
  | cons x s ih =>
    obtain ⟨fresh,u⟩ := List.nodup_cons.mp nd
    obtain ⟨nd,no⟩ := ih u
    constructor
    · rw [edges,List.nodup_append]
      refine ⟨?_,nd,?_⟩
      · unfold List.Nodup
        rw [List.pairwise_map]
        simp only [ne_eq,Prod.mk.injEq,true_and]
        exact List.Nodup.sublist List.filter_sublist u
      · intro e m b n h
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
        subst b
        exact fresh (endpoints n).1
    intro a b m r
    rcases (add G x a b s).mp m with ⟨rfl,_,_⟩|k <;>
      rcases (add G _ b a s).mp r with ⟨rfl,w,_⟩|j
    · exact fresh w
    · exact fresh (endpoints j).2.1
    · exact fresh (endpoints k).2.1
    · exact no a b k j

theorem proper_iff (h : presents G E) : proper E p q ↔ Proper G.edge (label p q) := by
  refine ⟨fun r x y e => ?_,fun u x y e => u x y ((h x y).mp (.inl e))⟩
  rcases (h x y).mpr e with a|a
  · exact r x y a
  · exact Ne.symm (r y x a)

theorem graph (h : Supports G s) (u : presents G E) :
    Colorable G.edge ↔ 0 < Z s E := by
  rw [four_iff (contains h u) h.1]
  constructor
  · rintro ⟨c,m⟩
    exact ⟨fun x => (c x).1,fun x => (c x).2,(proper_iff u).mpr m⟩
  · rintro ⟨p,q,m⟩
    exact ⟨_,(proper_iff u).mp m⟩

theorem exit (w : Completion.scene G s v Y fs) :
    DoubleUse G v ↔ 0 < Z s (edges G s) :=
  (double_iff w.wheel.rim rfl).trans (graph w.supp (present w.supp))

def strict := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs → 0 < Z s (edges G s)

theorem four_iff_strict : FourColor ↔ strict := by
  rw [Completion.four_iff_exit]
  exact ⟨fun h V G s v Y fs w => (exit w).mp (h V G s v Y fs w),
    fun h V G s v Y fs w => (exit w).mpr (h V G s v Y fs w)⟩

end Xinghan.Joint.AdjacencySum
