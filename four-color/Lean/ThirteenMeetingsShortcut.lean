import ThirteenMeetingsMinus

/-! 去掉一个点后，两位邻点之间若只能用圈上的顶点，就必须遇见圈上的其余每一个点。 -/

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

theorem last_edge (p : Travel G.edge a b A) (m : a ≠ b) : ∃ i, (i,b) ∈ A := by
  induction p with
  | here => contradiction
  | @next i j k D e p ih =>
    by_cases t : j = k
    · subst j
      exact ⟨_,List.mem_cons_self⟩
    obtain ⟨v,f⟩ := ih t
    exact ⟨_,List.mem_cons_of_mem _ f⟩

theorem stay_one (h : blocked G K S T) (p : Walk G.edge K x y)
    (l : ∀ i, K i → S i) (f : T x) : T y := by
  induction p with
  | start => exact f
  | @step i j m e w ih =>
    exact Classical.byContradiction fun r => h _ _ m.ends (l _ m.ends) ih w (l _ w) r (undirect e)

theorem no_shortcut (h : peripheral G s D) (p : (x,a) ∈ D) (q : (b,x) ∈ D)
    (l : Walk G.edge K a b) (k : ∀ i, K i → minusOne D x i)
    (m : z ∈ nodes D) (n : z ≠ x) : K z := by
  apply Classical.byContradiction
  intro r
  obtain ⟨E,g,u,d,e⟩ := rebase h (at_source p)
  obtain ⟨A,B,rfl,w,v,_⟩ := u.split_at ((d z).mpr m)
  have f := disjoint_append g.simple
  have t := starts w (List.ne_nil_of_length_pos (length_ne w n.symm))
  have y := (List.mem_append.mp (e.mem_iff.mpr p)).resolve_right
    (fun j => f _ t (at_source j))
  have z₁ := (finishes w y).resolve_right (fun e => r (e ▸ l.begins))
  obtain ⟨i,c⟩ := last_edge v n
  have t₀ := end_key g.tocircuit (List.mem_append_right A c) (e.mem_iff.mpr q)
  have t₁ := no_jump (K := K) g.tocircuit w v
    (fun i u => ⟨(k _ u).2,fun e => r (e ▸ u)⟩)
  have j := stay_one t₁ l (fun i u => (d i).mpr (k _ u).1) z₁
  exact f _ j (t₀ ▸ at_source c)

end Xinghan.Joint.Meetings
