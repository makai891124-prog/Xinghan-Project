import ThirteenRankCap

/-! 只从可漏一行的整数检验推出欧拉型边数界。全程不要求检验行是互不相同的圈。 -/

namespace Xinghan.Joint.Rank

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

theorem edge_bounds (u : Supports G s) (p : atlas G fs) (n : 3 ≤ s.length) :
    degreeSum G.edge s + 12 ≤ 6 * s.length ∧
      (triangle_free G → degreeSum G.edge s + 8 ≤ 4 * s.length) := by
  by_cases h : 2 * s.length < degreeSum G.edge s + 2
  · obtain ⟨v,r⟩ := clean u p
    have low := rows_lower u v (by omega) h
    obtain ⟨a,b⟩ := row_limits u v r
    exact ⟨by omega,fun f => by have := b f; omega⟩
  exact ⟨by omega,fun _ => by omega⟩

end Xinghan.Joint.Rank
