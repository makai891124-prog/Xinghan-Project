import FifteenMeanThree

/-!
第三、四问后全灭，人数上界分别为五、二。再问三号线，一定会亮。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

theorem bound_three : cards (remain stage)≤5 := by
  let g := unite (people (dot u)) (people (dot w'))
  let h := people (duo u w')
  have a : Apart h g := fun y t m => (Bool.or_eq_true_iff.mp m).elim
    (disjoint_pair (v:=u) (w:=w') rfl u y t) (disjoint_pair (v:=u) (w:=w') rfl w' y t)
  have b : cards (unite h g)=5 := by
    rw [joined a]
    unfold g h
    rw [joined (dot_disjoint (by decide)),dot_cards,dot_cards,pair_count (v:=u) (w:=w') (by decide) rfl]
    rfl
  rw [← b]
  apply smaller
  intro y t
  obtain ⟨p,q,m⟩ := grounded t
  cases p <;> cases q
  · exact (none_here m).elim
  · rw [second_only] at m
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inr (lives.mpr m))))
  · rw [first_only] at m
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inl (lives.mpr m))))
  rw [joint] at m
  exact Bool.or_eq_true_iff.mpr (.inl (lives.mpr m))

theorem fourth_one (k : remain stage x=true) (i : lamp (label (rim 1)) x=false) :
    Shows (dot w') x := by
  obtain ⟨p,q,m⟩ := grounded k
  have y : p=false := by
    have t : (false ^^ p)=false := (edge_read (rim 1) m).symm.trans i
    simpa using t
  subst p
  cases q
  · exact (none_here m).elim
  rw [second_only] at m;exact m

def line := Faces.along stage
def next := line++[wire 1]
def pattern := next++[wire 3]

theorem four_bound : cards (dimmed next)≤2 := by
  rw [next,dim_append,dim_cons,line,dim_face,← dot_cards w']
  apply smaller
  intro x i
  obtain ⟨j,k⟩ := Bool.and_eq_true_iff.mp i
  exact lives.mpr (fourth_one j (of_decide_eq_true k))

theorem own (p : Probe) (i : p∈pattern) : fee p=1 := by
  change p∈[wire 0,wire 4,wire 8,wire 1,wire 3] at i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem last_lamp (h : dimmed next x=true) : lamp (shape (wire 3)) x=true := by
  rw [next,dim_append,dim_cons,line,dim_face] at h
  obtain ⟨j,k⟩ := Bool.and_eq_true_iff.mp h
  exact edge_read (rim 3) (fourth_one j (of_decide_eq_true k))

theorem enough : Hits pattern := by
  intro d h
  apply Classical.byContradiction
  intro k
  have f : dimmed pattern (save d)=true := by simpa [waits,h,actual] using k
  rw [pattern,dim_append,dim_cons] at f
  obtain ⟨j,m⟩ := Bool.and_eq_true_iff.mp f
  have z : lamp (shape (wire 3)) (save d)=false := of_decide_eq_true m
  rw [last_lamp j] at z
  cases z

end Xinghan.Marked.Listen.Hear.Mean
