import ThirteenCoverSame

/-! 对每种圈的顶点集选一份代表。只用有限支撑，不枚举平面图。 -/

namespace Xinghan.Joint.Cover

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

structure book (G : Graph V) (s : List V) (rows : List (List (Edge V))) : Prop where
  ring : ∀ D ∈ rows, peripheral G s D
  once : (rows.map along).Nodup
  all : ∀ D, peripheral G s D → along D ∈ rows.map along

theorem choose_rows (G : Graph V) (s : List V) (t : List (V → Prop)) :
    ∃ rows : List (List (Edge V)), (∀ D ∈ rows, peripheral G s D) ∧ (rows.map along).Nodup ∧
      ∀ D, peripheral G s D → along D ∈ t → along D ∈ rows.map along := by
  induction t with
  | nil =>
    exact ⟨[],fun _ m => (List.not_mem_nil m).elim,.nil,fun _ _ m => (List.not_mem_nil m).elim⟩
  | cons S t ih =>
    obtain ⟨rows,r,n,m⟩ := ih
    by_cases p : ∃ D, peripheral G s D ∧ along D = S ∧ S ∉ rows.map along
    · obtain ⟨D,h,e,a⟩ := p
      refine ⟨D::rows,?_,?_,?_⟩
      · intro E l
        rcases List.mem_cons.mp l with f|f
        · exact f.symm ▸ h
        exact r _ f
      · rw [List.map_cons,List.nodup_cons,e]
        exact ⟨a,n⟩
      intro E k l
      rw [List.map_cons,List.mem_cons,e]
      exact (List.mem_cons.mp l).imp_right (m E k)
    refine ⟨rows,r,n,?_⟩
    intro D h l
    rcases List.mem_cons.mp l with e|e
    · rw [e]
      exact Classical.byContradiction fun f => p ⟨D,h,e,f⟩
    exact m D h e

theorem get_book (u : Supports G s) : ∃ rows, book G s rows := by
  obtain ⟨t,h⟩ := finite_sets s
  obtain ⟨rows,r,n,k⟩ := choose_rows G s t
  exact ⟨rows,r,n,fun D v =>
    k D v (h _ fun _ m => located u v.closed.choose_spec m)⟩

theorem book.read (b : book G s rows) (p : skew W)
    (h : peripheral G s D) (n : total D W ≠ 0) :
    ∃ E ∈ rows, along E = along D ∧ total E W ≠ 0 := by
  obtain ⟨E,m,q⟩ := List.mem_map.mp (b.all _ h)
  exact ⟨E,m,q,fun f => n (same_ring p (b.ring _ m) h q f)⟩

end Xinghan.Joint.Cover
