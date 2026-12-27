import ThirteenMeetingsIn

/-! 从圈上扣除一个顶点，剩下的点仍沿原圈连通。 -/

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

def minusOne (D : List (Edge V)) (x i : V) := i ∈ nodes D ∧ i ≠ x

theorem minus_connected (h : peripheral G s D) (m : x ∈ nodes D)
    (p : minusOne D x a) (q : minusOne D x b) :
    Walk G.edge (minusOne D x) a b := by
  obtain ⟨E,r,t,g,_⟩ := rebase h m
  have l := r.size
  cases t with
  | here => simp at l
  | @next i j z A e f =>
    have n : A ≠ [] := by rintro rfl; simp at l
    have y := r.simple
    rw [nodes_cons,List.nodup_cons] at y
    have w (u : V) : along A u ↔ minusOne D x u := by
      rw [minusOne,←g u,nodes_cons,List.mem_cons,along]
      constructor
      · exact fun k => ⟨.inr k,by rintro rfl; exact y.1 k⟩
      exact fun k => k.1.resolve_left k.2
    have c := (segment f n).1
    exact Fixed.stay_inside ((reverse_walk (c.2 _ ((w a).mpr p))).append (c.2 _ ((w b).mpr q)))
      fun i h => (w i).mp h.ends

theorem around (h : peripheral G s D) (m : x ∈ nodes D) :
    ∃ a b, (x,a) ∈ D ∧ (b,x) ∈ D ∧ a ≠ b ∧
      ∀ i, i ∈ nodes D → G.edge x i → i = a ∨ i = b := by
  obtain ⟨⟨i,a⟩,p,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,q⟩ := inbound h.tocircuit (at_source p)
  exact ⟨a,b,p,q,by rintro rfl; exact no_back h p q,fun _ => adjacent h.tocircuit p q⟩

end Xinghan.Joint.Meetings
