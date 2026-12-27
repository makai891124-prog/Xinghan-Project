import ThirteenExcursionCommon

/-! 无弦简单圈上的每一点有一条出边与一条入边。两条边不能接到同一邻点。 -/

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

theorem key_unique {α β : Type} {l : List α} {f : α → β} {a b : α}
    (p : (l.map f).Nodup) (m : a ∈ l) (n : b ∈ l) (g : f a = f b) : a = b := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    rw [List.map_cons,List.nodup_cons] at p
    rcases List.mem_cons.mp m with r|r <;> rcases List.mem_cons.mp n with k|k
    · exact r.trans k.symm
    · subst a
      exact (p.1 (List.mem_map.mpr ⟨_,k,g.symm⟩)).elim
    · subst b
      exact (p.1 (List.mem_map.mpr ⟨_,r,g⟩)).elim
    exact ih p.2 r k

theorem key_eq (p : (nodes D).Nodup) (l : (x,a) ∈ D) (r : (x,b) ∈ D) : a = b := by
  have g := key_unique p l r (show (x,a).1 = (x,b).1 from rfl)
  exact congrArg Prod.snd g

theorem first_last (p : Travel G.edge a b D) : (nodes D ++ [b]) = a :: D.map Prod.snd := by
  induction p with
  | here => rfl
  | next m k ih =>
    rw [nodes_cons,List.cons_append,ih]
    rfl

theorem rotated_ends (p : Travel G.edge a a D) : (nodes D).Perm (D.map Prod.snd) :=
  (List.perm_cons a).mp ((List.perm_append_singleton a (nodes D)).symm.trans
    (by rw [first_last p]))

theorem end_key (h : circuit G D) (l : (a,x) ∈ D) (r : (b,x) ∈ D) : a = b := by
  have p := (rotated_ends h.closed.choose_spec).nodup_iff.mp h.simple
  have g := key_unique p l r (show (a,x).2 = (b,x).2 from rfl)
  exact congrArg Prod.fst g

end Xinghan.Joint.Meetings
