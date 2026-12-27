import ThirteenPeripheryChord

/-! 围绕指定顶点扩大被避开的连通区。只增加一名相邻顶点，仍不离开给定的有限支撑。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

structure region (G : Graph V) (s : List V) (x : V) (S : V → Prop) : Prop where
  root : S x
  inside : ∀ i, S i → i ∈ s
  visits : ∀ i, S i → Walk G.edge S x i

def beside (G : Graph V) (S : V → Prop) (i : V) :=
  ¬S i ∧ ∃ y, S y ∧ G.edge y i

def extra (S : V → Prop) (i z : V) := S z ∨ z = i

theorem start_region (G : Graph V) (m : x ∈ s) : region G s x (fun i => i = x) :=
  ⟨rfl,fun _ h => h.symm ▸ m,by rintro _ rfl; exact .start rfl⟩

theorem region.grow (r : region G s x S) (k : beside G S i) (u : Supports G s) :
    region G s x (extra S i) := by
  obtain ⟨_,y,n,e⟩ := k
  have f (j) (p : S j) : Walk G.edge (extra S i) x j :=
    Fixed.stay_inside (r.visits j p) (fun _ t => .inl t.ends)
  refine ⟨.inl r.root,?_,?_⟩
  · rintro j (l|rfl)
    · exact r.inside _ l
    exact (u.2 _ _ e).2
  rintro j (l|rfl)
  · exact f _ l
  exact (f _ n).step (.inl e) (.inr rfl)

noncomputable def room (s : List V) (S : V → Prop) := (s.filter fun i => decide (¬S i)).length

theorem less_room (m : i ∈ s) (n : ¬ S i) : room s (extra S i) < room s S := by
  unfold room
  induction s with
  | nil => cases m
  | cons a l ih =>
    rw [List.filter_cons,List.filter_cons]
    by_cases k : a = i
    · subst a
      have b : (l.filter (fun x => decide (¬extra S i x))).length ≤
          (l.filter (fun x => decide (¬S x))).length := by
        have h : ((l.filter fun x => decide (¬S x)).filter fun x => decide (x ≠ i)) =
            (l.filter fun x => decide (¬extra S i x)) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro b _
          simp [extra,Bool.and_comm]
        rw [←h]
        exact List.length_filter_le _ _
      simp [extra,n] at b ⊢
      omega
    have t := ih ((List.mem_cons.mp m).resolve_left (Ne.symm k))
    have w : extra S i a ↔ S a := by simp [extra,k]
    by_cases g : S a <;> simpa [w,g] using t

end Xinghan.Joint.Periphery
