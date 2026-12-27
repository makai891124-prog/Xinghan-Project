import ThirteenPeripheryNodes

/-! 固定一个要避开的区域。在仍有反例时取最短反例，因而它自己没有重复的起点。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

def works (G : Graph V) (P : List (Edge V) → Prop) (S : V → Prop) :=
  ∀ a D, Travel G.edge a a D → avoids D S → P D

structure shortest (G : Graph V) (P : List (Edge V) → Prop) (S : V → Prop)
    (a : V) (D : List (Edge V)) : Prop where
  route : Travel G.edge a a D
  off : avoids D S
  bad : ¬P D
  less : ∀ b E, Travel G.edge b b E → avoids E S → E.length < D.length → P E

theorem choose_short {D : List (Edge V)} {a : V}
    (h : Travel G.edge a a D) (m : avoids D S) (g : ¬P D) :
    ∃ b E, shortest G P S b E := by
  by_cases k : ∀ b E, Travel G.edge b b E → avoids E S → E.length < D.length → P E
  · exact ⟨_,_,h,m,g,k⟩
  simp only [not_forall] at k
  obtain ⟨b,E,t,r,l,z⟩ := k
  exact choose_short t r z
termination_by D.length

theorem shortest.live (h : shortest G P S a D) (p : additive P) : D ≠ [] :=
  fun e => h.bad (e.symm ▸ p.zero)

theorem shortest.simple (h : shortest G P S a D) (p : additive P) : (nodes D).Nodup := by
  apply Classical.byContradiction
  intro dup
  obtain ⟨u,A,B,C,rfl,i,j,k,m,n⟩ := h.route.split_repeat dup
  obtain ⟨z,g⟩ := avoids_add.mp h.off
  obtain ⟨l,q⟩ := avoids_add.mp z
  have f := h.less u B j q (by simp only [List.length_append]; omega)
  have r := h.less a (A ++ C) (i.join k) (avoids_add.mpr ⟨l,g⟩)
    (by simp only [List.length_append]; omega)
  exact h.bad (p.sum f r fun _ _ => by simp only [net_add]; omega)

end Xinghan.Joint.Periphery
