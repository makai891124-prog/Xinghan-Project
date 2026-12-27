import ThirteenPeripheryShort

/-! 改变闭走起点保持最短性。在两点之间少于两步的路，非空时必定直接经过这条边。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

theorem shortest.turn (h : shortest G P S a D) (p : additive P) (m : x ∈ nodes D) :
    ∃ A B, D = A ++ B ∧ shortest G P S x (B ++ A) := by
  obtain ⟨u,v,rfl,l,r,_⟩ := h.route.split_at m
  obtain ⟨y,z⟩ := avoids_add.mp h.off
  refine ⟨u,v,rfl,r.join l,avoids_add.mpr ⟨z,y⟩,fun g => h.bad (p.turn g),?_⟩
  intro b F t j g
  exact h.less b F t j (by rw [List.length_append,Nat.add_comm]; rwa [List.length_append] at g)

theorem length_ne (r : Travel G.edge x y D) (n : x ≠ y) : 0 < D.length := by
  cases r with
  | here => exact (n rfl).elim
  | next => exact Nat.zero_lt_succ _

theorem at_least_two (r : Travel G.edge x y D) (m : x ≠ y) (n : (x,y) ∉ D) :
    2 ≤ D.length := by
  cases r with
  | here => exact (m rfl).elim
  | next e l =>
    cases l with
    | here => exact (n List.mem_cons_self).elim
    | next => simp

theorem shortest.end_chord (h : shortest G P S a (A ++ B))
    (g : Travel G.edge a b A) (k : Travel G.edge b a B) (e : G.edge a b)
    (n : ¬meeting (A ++ B) a b) (p : additive P) : False := by
  have d : a ≠ b := by rintro rfl; exact G.irr _ e
  have s := at_least_two g d (fun z => n (.inl (List.mem_append_left _ z)))
  have t := at_least_two k d.symm (fun z => n (.inr (List.mem_append_right _ z)))
  obtain ⟨l,r⟩ := avoids_add.mp h.off
  have y := l _ (starts g (by rintro rfl; simp at s))
  have z := r _ (starts k (by rintro rfl; simp at t))
  have i := h.less b _ (.next (G.symm e) g) (avoids_cons.mpr ⟨z,l⟩)
    (by simp only [List.length_cons,List.length_append]; omega)
  have j := h.less a _ (.next e k) (avoids_cons.mpr ⟨y,r⟩)
    (by simp only [List.length_cons,List.length_append]; omega)
  apply h.bad
  apply p.sum i j
  intro u v
  change flow (A ++ B) u v = flow ([(b,a)] ++ A) u v + flow ([(a,b)] ++ B) u v
  simp only [net_add]
  have := net_pair b a u v
  omega

end Xinghan.Joint.Periphery
