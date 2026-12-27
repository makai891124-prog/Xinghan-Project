import ThirteenRankClean

/-! 每删一条不能由势差表示的单位边，检验表少一行，最后一次合并仍留下至少一行。 -/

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

theorem can_reduce (u : Supports G s) (p : atlas G fs) (n : 1 ≤ s.length)
    (t : 2 * s.length < degreeSum G.edge s + 2) :
    ∃ x y, G.edge x y ∧ ¬Integrates G.edge (unitEdge x y) := by
  apply Classical.byContradiction
  intro k
  have z : ∀ f ∈ fs, ¬active f := by
    rintro f m ⟨a,b,e⟩
    have v := p.ok f m
    exact k ⟨a,b,(trace_edge v e).1,fun l => e (v.clear (unit_skew _ _) l)⟩
  have tree : Crossing.acyclic G := by
    intro W w
    apply Classical.byContradiction
    intro bad
    have q := p.find _ w bad
    have h : mass fs (fun f => signal (f W)) = 0 := by
      apply empty_mass
      intro f m
      rw [inactive u (p.ok f m) (z f m) w]
      simp [signal]
    omega
  exact Nat.not_lt.mpr (tree.edge_bound u n) t

theorem rows_lower {G : Graph V} {fs : List (functional V)}
    (u : Supports G s) (p : atlas G fs) (n : 1 ≤ s.length)
    (t : 2 * s.length < degreeSum G.edge s + 2) :
    degreeSum G.edge s + 4 ≤ 2 * (s.length + fs.length) := by
  obtain ⟨x,y,e,b⟩ := can_reduce u p n t
  obtain ⟨ts,r,h,k⟩ := delete_bad p e b
  have w := degree_drop u e
  by_cases c : 2 * s.length < degreeSum (skip G x y).edge s + 2
  · have g := rows_lower (Eliminate.skip_support u x y) r n c
    omega
  omega
termination_by fs.length
decreasing_by omega

end Xinghan.Joint.Rank
