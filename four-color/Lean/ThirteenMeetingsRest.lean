import ThirteenMeetingsEnds

/-! 删掉公共边的两端，沿圈剩下的部分是一块相连的区域，同时接触两个端点。 -/

namespace Xinghan.Joint.Meetings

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

def restOf (D : List (Edge V)) (x y i : V) := along D i ∧ i ≠ x ∧ i ≠ y

theorem forward_rest (h : peripheral G s D) (e : (x,y) ∈ D) :
    ∃ z, bridge G (restOf D x y) z x y := by
  obtain ⟨E,p,t,w,m⟩ := rebase h (at_source e)
  have n := p.simple
  have g := p.size
  have o := m.mem_iff.mpr e
  cases t with
  | here => contradiction
  | @next _ j _ _ a u =>
    have f := key_eq n o List.mem_cons_self
    subst y
    cases u with
    | here => simp at g
    | @next _ k _ l d r =>
      have b : l ≠ [] := by rintro rfl; simp at g
      obtain ⟨y,v⟩ := segment r b
      rw [nodes_cons,nodes_cons,List.nodup_cons,List.nodup_cons] at n
      have same : restOf D x j = along l := by
        funext i
        apply propext
        unfold restOf along
        rw [←w i,nodes_cons,nodes_cons,List.mem_cons,List.mem_cons]
        constructor
        · rintro ⟨(t|t|t),e,k⟩
          · contradiction
          · contradiction
          exact t
        intro t
        exact ⟨.inr (.inr t),by rintro rfl; exact n.1 (List.mem_cons_of_mem _ t),
          by rintro rfl; exact n.2.1 t⟩
      rw [same]
      exact ⟨k,y,v,k,y.1,G.symm d⟩

end Xinghan.Joint.Meetings
