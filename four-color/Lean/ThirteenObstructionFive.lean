import ThirteenRankResult

/-! 五个两两相邻的点给出至少二十个有向边端，超过十八的上界。 -/

namespace Xinghan.Joint.Obstruction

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
open Xinghan.Joint.Omit
variable {π : V → V}
open Xinghan.Joint.Transfer
open Xinghan.Joint.Rank (triangle_free edge_bounds)

theorem clique_edges (p : s.Pairwise G.edge) (m : x ∈ s) (n : y ∈ s) (d : x ≠ y) :
    G.edge x y := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    have g := List.pairwise_cons.mp p
    rcases List.mem_cons.mp m with t|t <;> rcases List.mem_cons.mp n with v|v
    · exact (d (t.trans v.symm)).elim
    · subst x
      exact g.1 y v
    · subst y
      exact G.symm (g.1 x t)
    exact ih g.2 t v

theorem no_five (u : Supports G s) (p : atlas G fs) : ¬ K5 G := by
  rintro ⟨l,k,r⟩
  let H := partGraph G (fun i => i ∈ l)
  obtain ⟨ts,h⟩ := inherited (H := H) u p (fun _ _ m => m.1)
  have n : l.Nodup := r.imp (fun {a b} e => show a ≠ b by rintro rfl; exact G.irr _ e)
  have v : Supports H l := ⟨n,fun _ _ m => m.2⟩
  have cover (i) (t : i ∈ l) : 4 ≤ (neighbors H.edge l i).length := by
    have sub : l.erase i ⊆ neighbors H.edge l i := by
      intro j m
      have y := List.mem_of_mem_erase m
      have d : i ≠ j := by rintro rfl; exact n.not_mem_erase m
      exact mem_neighbors.mpr ⟨y,clique_edges r t y d,t,y⟩
    have a := (n.erase i).length_le_of_subset sub
    rw [List.length_erase_of_mem t,k] at a
    exact a
  have b : 4 * l.length ≤ degreeSum H.edge l := Euler.sum_lower _ _ _ cover
  have c := (edge_bounds v h (by omega)).1
  omega

end Xinghan.Joint.Obstruction
