import ThirteenCoverTwin

/-! 一个简单圈读数为零就能沿圈定势。换起点或换方向不改变检验的结果。 -/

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

theorem path_potential (h : Travel G.edge a b D) (n : (nodes D).Nodup)
    (m : b ∉ nodes D) (W : V → V → Int) :
    ∃ ψ : V → Int, ψ a = -total D W ∧ ψ b = 0 ∧
      ∀ i j, (i,j) ∈ D → W i j = ψ j - ψ i := by
  induction h with
  | here => exact ⟨fun _ => 0,by simp [total],rfl,fun _ _ k => (List.not_mem_nil k).elim⟩
  | @next i j b D e f ih =>
    rw [nodes_cons,List.nodup_cons] at n
    rw [nodes_cons,List.mem_cons,not_or] at m
    obtain ⟨ψ,l,q,r⟩ := ih n.2 m.2
    let χ := fun z => if z = i then ψ j - W i j else ψ z
    have off (z) (d : z ≠ i) : χ z = ψ z := ite_eq_right d
    have at_i : χ i = ψ j - W i j := ite_eq_left rfl
    refine ⟨χ,by rw [at_i,total_cons,l]; omega,(off _ m.1).trans q,?_⟩
    intro x y k
    rcases List.mem_cons.mp k with t|t
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      rw [at_i,off _ (by rintro rfl; exact G.irr _ e)]
      omega
    have dx : x ≠ i := by rintro rfl; exact n.1 (at_source t)
    have dy : y ≠ i := fun eq => (finishes f t).elim
      (fun v => n.1 (eq ▸ v)) (fun v => m.1 (v.symm.trans eq))
    rw [off _ dx,off _ dy,r _ _ t]

theorem ring_potential (h : Travel G.edge a a D) (n : (nodes D).Nodup)
    (g : total D W = 0) : ∃ ψ : V → Int, ∀ i j, (i,j) ∈ D → W i j = ψ j - ψ i := by
  cases h with
  | here => exact ⟨fun _ => 0,fun _ _ k => (List.not_mem_nil k).elim⟩
  | @next a j _ D e f =>
    rw [nodes_cons,List.nodup_cons] at n
    obtain ⟨ψ,p,q,r⟩ := path_potential f n.2 n.1 W
    refine ⟨ψ,?_⟩
    intro i k m
    rcases List.mem_cons.mp m with t|t
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      rw [total_cons] at g
      omega
    exact r _ _ t

end Xinghan.Joint.Cover
