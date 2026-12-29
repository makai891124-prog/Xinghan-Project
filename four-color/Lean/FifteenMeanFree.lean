import FifteenTaskScope

/-!
三次单点题都灭，至少还剩五份记忆。两张相对的空面，可以分别单翻或同时翻，三种情形互斥，人数恰好是二、二、一。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

theorem tied_size (t : Tied g) : 5≤cards g := by
  obtain ⟨h,d,i,j,m,_,_,a,b⟩ := t
  have := sub_sum i j m
  omega

theorem positive (u : g x=true) : 1≤cards g := by
  rw [← one_full x]
  apply all_step
  intro y
  rw [unit_indicator]
  by_cases e : x=y
  · subst y; simp [u,yes]
  simp only [e,ite_false]
  cases g y <;> decide

theorem dot_disjoint (u : v≠w) : Apart (people (dot v)) (people (dot w)) := by
  obtain ⟨a,i,j,_,_⟩ := fourth v w v w
  apply unlike (u:=w) (v:=a)
  · simp [dot,u.symm,i]
  simp [dot,j]

theorem pair_count (u : v≠w) (a : v.1=w.1) :
    cards (people (duo v w))=1 := by
  have k : Plain (duo v w) := fun i => by simp [duo_mix,a]
  apply count_none k
  apply Classical.byContradiction
  intro t
  obtain ⟨z,h⟩ := equal_faces k t
  obtain ⟨b,i,j,_,_⟩ := fourth v w v w
  have e := (h v).trans (h b).symm
  simp [duo,Faces.plus,dot,i,j,u] at e

theorem disjoint_pair (a : v.1=w.1) (c : Face) :
    Apart (people (duo v w)) (people (dot c)) := by
  apply different_mix (i:=c.1)
  simp [duo_mix,dot_mix,a]

def unite (g h : Event) := fun x => g x || h x

theorem joined (d : Apart g h) : cards (unite g h)=cards g+cards h := by
  unfold cards
  rw [← all_add]
  apply congrArg all
  funext x
  unfold unite
  cases i : g x <;> cases k : h x <;> first | rfl | exact (d _ i k).elim

theorem five_left (i : Floor.free l v) (j : Floor.free l w) (u : v≠w) : 5≤cards (remain l) := by
  by_cases a : v.1=w.1
  · have k : Silent (duo v w) l := by
      intro e f
      rw [duo,sum_edge,still_dot i e f,still_dot j e f]
      rfl
    have h : Holds (unite (people (dot v)) (people (dot w))) (remain l) :=
      fun x t => (Bool.or_eq_true_iff.mp t).elim (behind (still_dot i) x) (behind (still_dot j) x)
    have c := sub_sum (behind k) h (fun x q f =>
      (Bool.or_eq_true_iff.mp f).elim (disjoint_pair a v x q) (disjoint_pair a w x q))
    rw [joined (dot_disjoint u),dot_cards,dot_cards,pair_count u a] at c
    exact c
  exact tied_size (adjacent_free i j a)

theorem at_three (a e r : Border) : 5≤cards (remain [a,e,r]) := by
  rcases form_three a e r with h|⟨v,w,i,j,t⟩
  · exact tied_size h
  exact five_left i j t

end Xinghan.Marked.Listen.Hear.Mean
