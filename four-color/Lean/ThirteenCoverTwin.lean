import ThirteenCoverGlue

/-! 一条非分离圈若漏检，取它的所有点作为禁点候选。任意一条边都能同时避开其中的一点。 -/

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

theorem ring_ample (u : Supports G s) (h : peripheral G s D) :
    ∃ a, ample s a (along D) := by
  obtain ⟨a,k,l⟩ := h.outside
  refine ⟨a,k,l,fun i t => located u h.closed.choose_spec t,?_⟩
  have len := h.size
  have some : ∃ x, x ∈ nodes D := by
    cases D with
    | nil => simp at len
    | cons e D => exact ⟨_,List.mem_map_of_mem List.mem_cons_self⟩
  obtain ⟨x,m⟩ := some
  obtain ⟨a,b,e,f,ab,_⟩ := around h m
  have v := (share_edge h.tocircuit (x := x) (y := a) (.inl e))
  have w := (share_edge h.tocircuit (x := b) (y := x) (.inl f))
  have xa : x ≠ a := by rintro rfl; exact G.irr _ v.2.2
  have bx : b ≠ x := by rintro rfl; exact G.irr _ w.2.2
  intro i j
  by_cases k₁ : i ≠ x ∧ j ≠ x
  · exact ⟨x,m,k₁⟩
  by_cases k₂ : i ≠ a ∧ j ≠ a
  · exact ⟨a,v.2.1,k₂⟩
  exact ⟨b,w.1,by grind only⟩

theorem detect_twice (u : Supports G s) (r : resilient G s) (g : broad G s)
    (p : skew W) (bad : ¬Integrates G.edge W) :
    ∃ D E, peripheral G s D ∧ peripheral G s E ∧ total D W ≠ 0 ∧ total E W ≠ 0 ∧
      along D ≠ along E := by
  have some : ∃ x, x ∈ s := Classical.byContradiction fun no =>
    bad ⟨fun _ => 0,fun _ _ e => (no ⟨_,(u.2 _ _ e).1⟩).elim⟩
  obtain ⟨x,x₀⟩ := some
  obtain ⟨D,h,q,_⟩ := detect u r (neighbors_ample u g x₀) p bad
  obtain ⟨a,t⟩ := ring_ample u h
  obtain ⟨E,k,l,i,m,n⟩ := detect u r t p bad
  exact ⟨D,E,h,k,q,l,fun eq => n (eq ▸ m : along E i)⟩

end Xinghan.Joint.Cover
