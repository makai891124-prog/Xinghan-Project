import ThirteenExcursionRebase

/-! 圈上的实边不能从一段内部直接跳到另一段内部。若有一条避开端点的路跨过去，它必须有一段在圈外。 -/

namespace Xinghan.Joint.Excursion

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse
open Xinghan.Joint.Crossing (arm)

variable {K M R : V → Prop} {m n : V}

theorem no_jump (h : circuit G (A ++ B)) (p : Travel G.edge a b A)
    (q : Travel G.edge b a B) (k : ∀ i, K i → i ≠ a ∧ i ≠ b) :
    blocked G K (along (A ++ B)) (along A) := by
  intro i j u m t v n z e
  have r := disjoint_append h.simple
  have d := (along_add.mp n).resolve_left z
  rcases h.full _ _ m n e with l|l
  · rcases List.mem_append.mp l with l|l
    · exact (finishes p l).elim z (k _ v).2
    exact r _ t (at_source l)
  rcases List.mem_append.mp l with l|l
  · exact z (at_source l)
  exact (finishes q l).elim (r _ t) (k _ u).1

theorem cannot_cross (u : Supports G s) (pl : Planar G)
    (h : peripheral G s (A ++ B)) (p : Travel G.edge a c A) (q : Travel G.edge c a B)
    (one : bridge G S x a c) (o : ∀ i, S i → i ∉ nodes (A ++ B))
    (k : ∀ i, K i → i ≠ a ∧ i ≠ c ∧ ¬S i)
    (m : i ∈ nodes A) (n : j ∈ nodes B) (w : Walk G.edge K i j) : False := by
  have g := no_jump (K := K) h.tocircuit p q fun _ f => ⟨(k _ f).1,(k _ f).2.1⟩
  obtain ⟨b,d,y,T,k₁,_,bm,k₂,dm,nd,t,r⟩ := (goes_outside g w
    (along_add.mpr (.inl m)) m (along_add.mpr (.inr n))
    (fun f => disjoint_append h.simple _ f n)).take
  obtain ⟨A₁,A₂,rfl,e,f,_⟩ := p.split_at bm
  obtain ⟨B₁,B₂,rfl,i₀,j₀,_⟩ := q.split_at ((along_add.mp dm).resolve_left nd)
  rw [←List.append_assoc] at h o
  refine no_alternation u pl h e f i₀ j₀ (k _ k₁).1.symm (k _ k₁).2.1
    (k _ k₂).2.1.symm (k _ k₂).1 one t ?_ o ?_
  · exact fun _ l b => (k _ (r _ b).1).2.2 l
  intro i m
  rw [List.append_assoc]
  exact (r i m).2

end Xinghan.Joint.Excursion
