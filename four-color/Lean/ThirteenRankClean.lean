import ThirteenRankTrace

/-! 在有限图上没有任何单位响应的行，对一切反对称读数都为零，可在计算行数前去掉。 -/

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

theorem inactive (u : Supports G s) (p : valid G f) (t : ¬active f)
    (w : skew W) : f W = 0 := by
  apply (smaller_graph u p).clear w
  exact ⟨fun _ => 0,fun i j e => (t ⟨i,j,e.2.1⟩).elim⟩

noncomputable def active_part (fs : List (functional V)) := fs.filter fun f => decide (active f)

theorem active_mass (fs : List (functional V)) {c : functional V → Nat}
    (h : ∀ f ∈ fs, ¬active f → c f = 0) : mass (active_part fs) c = mass fs c := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have k := ih (fun t m => h t (List.mem_cons_of_mem _ m))
    by_cases v : active f
    · rw [show active_part (f::fs) = f::active_part fs by simp [active_part,v],
        mass_cons,mass_cons,k]
    rw [show active_part (f::fs) = active_part fs by simp [active_part,v],
      k,mass_cons,h f List.mem_cons_self v,Nat.zero_add]

theorem clean (u : Supports G s) (p : atlas G fs) :
    atlas G (active_part fs) ∧ ∀ r ∈ active_part fs, active r := by
  refine ⟨⟨fun r t => p.ok r (List.mem_filter.mp t).1,?_,?_⟩,
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2⟩
  · intro i j
    rw [active_mass fs]
    · exact p.load _ _
    intro f m h
    rw [inactive u (p.ok _ m) h (unit_skew i j)]
    rfl
  intro W w b
  rw [active_mass fs]
  · exact p.find _ w b
  intro f m h
  rw [inactive u (p.ok _ m) h w]
  simp [signal]

end Xinghan.Joint.Rank
