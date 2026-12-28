import FourteenSignedSumResult

/-! 按顶点表逐行加入尚未出现的邻接边。连接两点的次序任取，每条无向边只用一次。 -/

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


def link (D : List (Edge V)) (x y : V) := (x,y) ∈ D ∨ (y,x) ∈ D
def simple (D : List (Edge V)) := D.Nodup ∧ ∀ x y, (x,y) ∈ D → (y,x) ∉ D
def presents (G : Graph V) (E : List (Edge V)) := ∀ x y, link E x y ↔ G.edge x y

theorem sub (d : simple D) (h : E.Sublist D) : simple E :=
  ⟨d.1.sublist h,fun x y k u => d.2 x y (h.subset k) (h.subset u)⟩

theorem contains (h : Supports G s) (p : presents G E) : inside s E :=
  fun x y m => h.2 x y ((p x y).mp (.inl m))

noncomputable def edges (G : Graph V) : List V → List (Edge V)
  | [] => []
  | x::l => ((l.filter (fun y => decide (G.edge x y))).map (fun y => (x,y))) ++ edges G l

theorem add (G : Graph V) (x a b : V) (s : List V) :
    (a,b) ∈ edges G (x::s) ↔ (a = x ∧ b ∈ s ∧ G.edge x b) ∨ (a,b) ∈ edges G s := by
  simp [edges]
  grind

theorem endpoints (m : (a,b) ∈ edges G s) : a ∈ s ∧ b ∈ s ∧ G.edge a b := by
  induction s with
  | nil => simp [edges] at m
  | cons x l ih =>
    rcases (add G x a b l).mp m with ⟨rfl,j,k⟩|n
    · exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ j,k⟩
    obtain ⟨i,j,k⟩ := ih n
    exact ⟨List.mem_cons_of_mem _ i,List.mem_cons_of_mem _ j,k⟩

theorem all (m : G.edge a b) (i : a ∈ s) (j : b ∈ s) : link (edges G s) a b := by
  induction s with
  | nil => simp at i
  | cons x s ih =>
    unfold link
    rw [add,add]
    rcases List.mem_cons.mp i with rfl|u
    · have k := List.mem_cons.mp j
      exact .inl (.inl ⟨rfl,k.resolve_left fun h => G.irr _ (h ▸ m),m⟩)
    rcases List.mem_cons.mp j with rfl|w
    · exact .inr (.inl ⟨rfl,u,G.symm m⟩)
    exact (ih u w).elim (fun e => .inl (.inr e)) fun e => .inr (.inr e)

theorem present (h : Supports G s) : presents G (edges G s) := by
  intro x y
  refine ⟨?_,fun m => all m (h.2 x y m).1 (h.2 x y m).2⟩
  rintro (m|m)
  · exact (endpoints m).2.2
  · exact G.symm (endpoints m).2.2

end Xinghan.Joint.AdjacencySum
