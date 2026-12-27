import ThirteenPeripheryTurn

/-! 最短反例必为至少三条边的无弦简单圈。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

theorem shortest.no_chords (h : shortest G P S a D) (p : additive P)
    (m : x ∈ nodes D) (n : y ∈ nodes D) (e : G.edge x y) : meeting D x y := by
  obtain ⟨A,B,rfl,t⟩ := h.turn p m
  rw [nodes_add,List.mem_append] at n
  obtain ⟨C,D,g,u,v,_⟩ := t.route.split_at (d := y)
    (show y ∈ nodes (B ++ A) by rw [nodes_add,List.mem_append]; exact n.symm)
  apply Classical.byContradiction
  intro r
  rw [g] at t
  apply t.end_chord u v e _ p
  rw [←g]
  simp only [meeting,List.mem_append] at *
  grind only

theorem shortest.long (h : shortest G P S a D) (p : additive P) : 3 ≤ D.length := by
  have t := h.route
  cases t with
  | here => exact (h.bad p.zero).elim
  | next e k =>
    cases k with
    | here => exact (G.irr _ e).elim
    | next _ l =>
      cases l with
      | here => exact (h.bad (p.pair _ _)).elim
      | next => simp

structure circuit (G : Graph V) (D : List (Edge V)) : Prop where
  closed : ∃ a, Travel G.edge a a D
  simple : (nodes D).Nodup
  size : 3 ≤ D.length
  full : ∀ i j, i ∈ nodes D → j ∈ nodes D → G.edge i j → meeting D i j

theorem shortest.circuit (h : shortest G P S a D) (p : additive P) : circuit G D :=
  ⟨⟨_,h.route⟩,h.simple p,h.long p,fun _ _ => h.no_chords p⟩

end Xinghan.Joint.Periphery
