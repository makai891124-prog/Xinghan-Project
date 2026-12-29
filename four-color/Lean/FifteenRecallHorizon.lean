import FifteenRecallFixed

/-!
在剩余 l 步中来得及亮的每种状态必须独占一个名字。其余状态全部合并为一个名字。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

def dist (n : Nat) (w : History) := (goal n w).1+(goal n w).2

theorem reaches (h : 3≤n) :
    (∃ t : History, t.length≤l ∧ Home n (t++w)) ↔ dist n w≤l := by
  constructor
  · rintro ⟨t,a,b⟩
    exact Nat.le_trans (least h b) a
  intro e
  obtain ⟨a,b⟩ := bounds (by omega : 0<n) w
  exact ⟨word _ _,by rw [word_len]; exact e,(reset_at a b).mpr rfl⟩

theorem closed (h : 3≤n) :
    By n l w v ↔ Same n w v ∨ (l<dist n w ∧ l<dist n v) := by
  have p : 0<n := by omega
  constructor
  · intro e
    by_cases a : dist n w≤l
    · left; rw [exact p,←finish_eq p]; exact early p e a
    by_cases b : dist n v≤l
    · left; rw [exact p,←finish_eq p]; exact (early p (fun _ f => (e _ f).symm) b).symm
    exact .inr ⟨by omega,by omega⟩
  rintro (u|⟨a,b⟩) t k
  · exact u t
  constructor
  · intro s
    exact False.elim ((Nat.not_le.mpr a) ((reaches h).mp ⟨t,k,s⟩))
  intro s
  exact False.elim ((Nat.not_le.mpr b) ((reaches h).mp ⟨t,k,s⟩))

def room (n k l : Nat) :=
  (List.range (limit n k)).filter fun i => decide (dist n (atTime k i)≤l)

def projected (n k l : Nat) (w : History) := (room n k l).idxOf (small n w)

def needed (n k l : Nat) := min (limit n k) ((room n k l).length+1)

theorem inside_room (o : n%2=1) (a : w.length=k) :
    small n w∈room n k l ↔ dist n w≤l := by
  have p : 0<n := by omega
  have f := fits p a
  obtain ⟨b,t⟩ := exact_example f
  have e : Same n (atTime k (small n w)) w := (reduced o (b.trans a.symm)).mpr t
  have c := (finish_eq p).mpr ((exact p).mp e)
  simp only [room,List.mem_filter,List.mem_range,f,dist,c,decide_eq_true_eq,true_and]

theorem no_overlap (s : List Nat) :
    s.idxOf i=s.idxOf j ↔ i=j ∨ (i∉s ∧ j∉s) := by
  constructor
  · intro e
    by_cases h : i∈s
    · have a := List.idxOf_lt_length_iff.mpr h
      have b : s.idxOf j<s.length := by rwa [←e]
      left
      rw [←List.getElem_idxOf a,←List.getElem_idxOf b]
      congr 1
    right
    exact ⟨h,fun k => h (List.idxOf_lt_length_iff.mp (by rw [e];exact List.idxOf_lt_length_iff.mpr k))⟩
  rintro (rfl|⟨a,b⟩)
  · rfl
  have x := mt List.idxOf_lt_length_iff.mp a
  have y := mt List.idxOf_lt_length_iff.mp b
  have g := List.idxOf_le_length (l:=s) (a:=i)
  have f := List.idxOf_le_length (l:=s) (a:=j)
  omega

theorem quotient (h : 3≤n) (o : n%2=1) (a : w.length=k) (b : v.length=k) :
    By n l w v ↔ projected n k l w=projected n k l v := by
  rw [closed h,reduced o (a.trans b.symm),projected,projected,no_overlap,
    inside_room o a,inside_room o b]
  omega

end Xinghan.Marked.Recall
