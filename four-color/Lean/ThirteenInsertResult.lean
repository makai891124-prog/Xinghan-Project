import ThirteenInsertKeep

/-! 对指定非分离圈上的任意缺边，两条弧和新增边都使用原表中的同一份顶点记录。 -/

namespace Xinghan.Joint.Insert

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

theorem diagonal (h : peripheral G s D) (n : 3 < D.length) :
    ∃ x y, x ∈ nodes D ∧ y ∈ nodes D ∧ x ≠ y ∧ ¬G.edge x y := by
  obtain ⟨x,w⟩ := h.closed
  have m := starts w (by rintro rfl; simp at n)
  obtain ⟨a,b,_,_,_,k⟩ := around h m
  apply Classical.byContradiction
  intro p
  have sub : nodes D ⊆ [x,a,b] := by
    intro i t
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    by_cases e : i = x
    · exact .inl e
    exact .inr (k _ t (Classical.byContradiction fun no => p ⟨x,i,m,t,Ne.symm e,no⟩))
  have z := h.simple.length_le_of_subset sub
  simp [nodes] at z
  omega

theorem chord_atlas (u : Supports G s) (pl : Planar G) (r : resilient G s)
    (g : broad G s) (h : peripheral G s D) (m : x ∈ nodes D) (n : y ∈ nodes D)
    (d : x ≠ y) (e : ¬G.edge x y) : ∃ fs, atlas (addEdge G x y) fs := by
  obtain ⟨rows,b⟩ := get_book u
  obtain ⟨E,k,p⟩ := List.mem_map.mp (b.all _ h)
  have a : along E x := p.symm ▸ (m : along D x)
  have f : along E y := p.symm ▸ (n : along D y)
  obtain ⟨L,t,w,q,z⟩ := rebase (b.ring _ k) a
  have old := rearrange (b.atlas_of u pl r g) ((List.perm_cons_erase k).map total)
  have eq : total E = total L := funext fun W => (Surgery.perm_total z W).symm
  rw [List.map_cons,eq] at old
  obtain ⟨A,B,rfl,o,l,_⟩ := w.split_at ((q _).mpr f)
  exact ⟨_,keep t o l e d old⟩

end Xinghan.Joint.Insert
