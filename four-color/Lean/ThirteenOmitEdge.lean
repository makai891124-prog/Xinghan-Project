import ThirteenOmitJoin

/-! 删去非桥时恰好合并两行，删去桥时所有行都可以留下。 -/

namespace Xinghan.Joint.Omit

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

theorem delete_bad (p : atlas G fs) (e : G.edge x y)
    (b : ¬Integrates G.edge (unitEdge x y)) :
    ∃ ts, atlas (skip G x y) ts ∧ fs.length = ts.length + 1 ∧ 0 < ts.length := by
  obtain ⟨f,g,rs,π,a,d,w⟩ := pair_of_bad p b
  obtain ⟨q,h⟩ := join_rows (rearrange p π) e a d w
  exact ⟨_,h,by rw [π.length_eq]; simp,by simp⟩

theorem delete_one (p : atlas G fs) (e : G.edge x y) : ∃ ts, atlas (skip G x y) ts := by
  by_cases t : Integrates G.edge (unitEdge x y)
  · refine ⟨fs,fun f m => independent (p.ok _ m) e
      ((p.ok _ m).clear (unit_skew _ _) t),p.load,?_⟩
    intro W w bad
    exact p.find W w fun ⟨ψ,k⟩ => bad ⟨ψ,fun i j h => k _ _ h.1⟩
  obtain ⟨ts,m,_⟩ := delete_bad p e t
  exact ⟨ts,m⟩

theorem along_zero (m : Walk (skip G x y).edge S a b) {ψ : V → Int}
    (h : ∀ i j, G.edge i j → unitEdge x y i j = ψ j - ψ i) : ψ a = ψ b := by
  induction m with
  | start => rfl
  | @step i j _ e _ ih =>
    have v : (skip G x y).edge i j := undirect e
    have t := h i j v.1
    rw [skip_null v] at t
    omega

theorem not_bridge (e : G.edge x y) (m : Walk (skip G x y).edge S x y) :
    ¬Integrates G.edge (unitEdge x y) := by
  rintro ⟨ψ,h⟩
  have d : x ≠ y := by rintro rfl; exact G.irr _ e
  have o := along_zero m h
  have t := h _ _ e
  simp [unitEdge,unitOf,d,o] at t

end Xinghan.Joint.Omit
