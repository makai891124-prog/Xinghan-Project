import FifteenFacesActual

/-!
自适应地找第一盏亮灯也要五问。最坏情况下，前面全部熄灭，只有在第一个亮灯出现以后才有机会走别的分支。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}
variable {l : List Border} {e : Border} {v w : Face}

def track : Physical → List Probe
  | stop => []
  | fork p k => p::track (k false)

def Wins (s : Physical) := ∀ d : Table,(save d).total=.b → true∈execute d s

def singleOnly (s : Physical) := ∀ p∈track s,fee p=1

theorem first_hit (s : Physical) (d : Table) :
    true∈execute d s ↔ ∃ p ∈ track s,high (askAt d p)=true := by
  induction s with
  | stop => simp [execute,track,logBits]
  | fork p k ih =>
    rw [track,some_more,execute,logBits,List.mem_cons]
    cases e : high (askAt d p) with
    | true => simp
    | false => simp only [Bool.true_eq_false,Bool.false_eq_true,false_or];exact ih false

theorem wins (s : Physical) : Wins s ↔ Hits (track s) := by
  simp only [Wins,Hits,first_hit]

def stopAt : List Probe → Physical
  | [] => stop
  | p::l => fork p (fun z => if z then stop else stopAt l)

theorem history (l : List Probe) : track (stopAt l)=l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [stopAt,track,ih]

theorem delayed (d : Table) (s : Physical) (h : true ∉ execute d s) :
    (execute d s).length=(track s).length := by
  induction s with
  | stop => rfl
  | fork p k ih =>
    rw [execute,logBits] at h
    rw [execute,logBits,track]
    cases e : high (askAt d p) with
    | true => simp [e] at h
    | false =>
      have m : true∉execute d (k false) := by simpa [e,execute] using h
      exact congrArg Nat.succ (ih false m)

theorem dark_if_short (h : singleOnly s) (m : (track s).length≤4) :
    ∃ d : Table,(save d).total=.b ∧ true∉execute d s := by
  apply Classical.byContradiction
  intro a
  have d : Wins s := fun v k => Classical.byContradiction (fun t => a ⟨v,k,t⟩)
  have u := paid_lower _ h ((wins _).mp d)
  omega

def plan := stopAt (along basis)

theorem short_plan : Wins plan ∧ singleOnly plan ∧ depth plan=5 := by
  have t : track plan=along basis := history _
  refine ⟨(wins _).mpr (t.symm ▸ (hits basis).mpr spanning),?_,rfl⟩
  intro p m
  rw [t] at m
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
  exact (face_question e).1


theorem hit_by (s : Physical) (d : Table) (n : Nat) :
    true∈(execute d s).take n ↔ ∃ p∈(track s).take n,high (askAt d p)=true := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    cases s with
    | stop => simp [execute,track,logBits]
    | fork p k =>
      rw [track,List.take_succ_cons,some_more,execute,logBits,List.take_succ_cons,List.mem_cons]
      cases e : high (askAt d p) with
      | true => simp
      | false => simp only [Bool.true_eq_false,Bool.false_eq_true,false_or];exact ih _

theorem unavoidable (h : singleOnly s) :
    ∃ d : Table,(save d).total=.b ∧ true∉(execute d s).take 4 := by
  apply Classical.byContradiction
  intro a
  have k : Hits ((track s).take 4) := fun v t =>
    (hit_by _ _ _).mp (Classical.byContradiction fun u => a ⟨v,t,u⟩)
  have u := paid_lower _ (fun _ p => h _ (List.mem_of_mem_take p)) k
  simp at u
  omega

theorem real_fifth (h : singleOnly s) (d : Wins s) :
    ∃ v : Table,(save v).total=.b ∧ 5≤(execute v s).length ∧ true∉(execute v s).take 4 := by
  obtain ⟨x,a,b⟩ := unavoidable h
  refine ⟨x,a,?_,b⟩
  apply Classical.byContradiction
  intro f
  have k : (execute x s).length≤4 := by omega
  rw [List.take_of_length_le k] at b
  exact b (d x a)

end Xinghan.Marked.Listen.Hear.Faces
