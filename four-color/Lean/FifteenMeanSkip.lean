import FifteenMeanSave

/-!
预先写好五题，只有前四次全灭才省掉末题。那时末题一定亮，所以不必实际观察也能补回完整记录。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

def saveLast : List Probe → Probe → Physical
  | [],_ => stop
  | p::U,q => fork p (fun v => if v then fixed (U++[q]) else saveLast U q)

theorem only_single (h : ∀ p∈U,fee p=1) (k : fee q=1) : Single (saveLast U q) := by
  induction U with
  | nil => exact True.intro
  | cons p U ih =>
    have a : ∀ p∈U,fee p=1 := fun p t => h _ (List.mem_cons_of_mem _ t)
    refine ⟨h p List.mem_cons_self,?_⟩
    intro v
    cases v
    · exact ih a
    apply fixed_one
    intro t m
    rcases List.mem_append.mp m with i|u
    · exact a _ i
    rw [List.mem_singleton.mp u,k]

theorem log_append (d : Table) (U : List Probe) (p : Probe) :
    execute d (fixed (U++[p]))=execute d (fixed U)++[high (askAt d p)] := by
  simp only [fixed_steps,List.map_append,List.map_cons,List.map_nil]

theorem shortcut (d : Table) (U : List Probe) (p : Probe) :
    execute d (saveLast U p)=
      if true∈execute d (fixed U) then execute d (fixed (U++[p])) else execute d (fixed U) := by
  induction U with
  | nil => simp [fixed_steps,saveLast];rfl
  | cons q U ih =>
    have a (V : List Probe) : execute d (fixed (q::V))=high (askAt d q)::execute d (fixed V) := rfl
    rw [List.cons_append,a,a,saveLast,execute,logBits]
    simp only [List.mem_cons]
    cases u : high (askAt d q)
    · simp only [Bool.true_eq_false,false_or,ite_false,Bool.false_eq_true]
      change false::execute d (saveLast U p)=_
      rw [ih]
      unfold execute
      split <;> rfl
    simp only [true_or,ite_true]

def recoverLast (k : Nat) (u : List Bool) :=
  if u.length=k then u++[true] else u

theorem recover (z : Hits (U++[p])) (w : Second d) :
    recoverLast U.length (execute d (saveLast U p))=execute d (fixed (U++[p])) := by
  rw [shortcut]
  split
  · simp [recoverLast,fixed_steps]
  next i =>
    have k : high (askAt d p)=true := by
      obtain ⟨t,a,b⟩ := z d w
      rcases List.mem_append.mp a with u|v
      · exact (i (by rw [fixed_steps];exact List.mem_map.mpr ⟨t,u,b⟩)).elim
      exact (List.mem_singleton.mp v) ▸ b
    rw [log_append,k]
    simp [recoverLast,fixed_steps]

theorem resume (z : Connected (l++[e])) :
    Relays (saveLast (Faces.along l) (wire (loc e))) := by
  have h := (hits _).mpr z
  have m : Faces.along (l++[e])=Faces.along l++[wire (loc e)] := by simp [Faces.along]
  rw [m] at h
  intro d b u v t
  apply (exact_see.mpr z) _ _ u v
  apply match_edge
  rw [m,← recover h u,← recover h v,t]

end Xinghan.Marked.Listen.Hear.Mean
