import ThirteenMeetingsKeys

/-! 三边以上的无重复闭走不能掉头。圈上同一顶点的入边和出边因此给出不同的邻点。 -/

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

theorem no_back_at (h : circuit G D) (r : Travel G.edge x x D)
    (m : (x,y) ∈ D) (n : (y,x) ∈ D) : False := by
  have l := h.size
  cases r with
  | here => contradiction
  | @next a b c A f p =>
    have e := key_eq h.simple m List.mem_cons_self
    subst y
    cases p with
    | here => simp at l
    | next j q =>
      have e := key_eq h.simple n (List.mem_cons_of_mem _ List.mem_cons_self)
      cases q with
      | here => simp at l
      | next =>
        have k := h.simple
        simp only [nodes_cons,List.nodup_cons,List.mem_cons] at k
        grind only

theorem no_back (h : peripheral G s D) (m : (x,y) ∈ D) (n : (y,x) ∈ D) : False := by
  obtain ⟨E,p,t,_,e⟩ := rebase h (at_source m)
  exact no_back_at p.tocircuit t (e.mem_iff.mpr m) (e.mem_iff.mpr n)

theorem inbound (h : circuit G D) (n : x ∈ nodes D) : ∃ b, (b,x) ∈ D := by
  obtain ⟨⟨a,b⟩,m,e⟩ := List.mem_map.mp ((rotated_ends h.closed.choose_spec).mem_iff.mp n)
  change b = x at e
  subst b
  exact ⟨_,m⟩

theorem adjacent (h : circuit G D) (p : (x,a) ∈ D) (q : (b,x) ∈ D)
    (n : i ∈ nodes D) (e : G.edge x i) : i = a ∨ i = b :=
  (h.full _ _ (at_source p) n e).imp (fun k => key_eq h.simple k p) (fun k => end_key h k q)

end Xinghan.Joint.Meetings
