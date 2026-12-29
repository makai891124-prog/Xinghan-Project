import FifteenPriorNight

/-!
选定一张有资格提前交卷的答卷。沿两侧各自的树问四次。全灭则省掉最后一题。早停者恰为这张答卷的全部真实输入。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}

theorem is_lit (x : Connected (l++[e])) (f : Silent F l) (n : ¬Constant F) :
    e.read F=true := by
  apply Classical.byContradiction
  intro v
  have a := Bool.eq_false_iff.mpr v
  apply n
  apply constant_on x
  intro t k
  rcases List.mem_append.mp k with j|j
  · exact f t j
  rwa [List.mem_singleton.mp j]

theorem member (i : x.total=.b) (t : Connected (l++[e]))
    (k : Silent F l) (v : ¬Constant F) :
    Silent (picture x) l ↔ people F x=true := by
  constructor
  · intro h
    have m : ∀ j∈l++[e],j.read (picture x)=j.read F := by
      intro j q
      rcases List.mem_append.mp q with a|a
      · rw [k _ a,h _ a]
      rw [List.mem_singleton.mp a,is_lit t k v,is_lit t h ((detected _).mp ⟨_,displays i⟩)]
    obtain ⟨z,g⟩ := Faces.difference t m
    exact lives.mpr ((funext g).symm ▸ aux_flip (displays i) z)
  intro p r m
  rw [← edge_read _ (displays i),edge_read _ (lives.mp p),k _ m]

theorem match_path (l : List Border) (d : Table) :
    execute d (fixed (Faces.along l))=rendered (save d) l := by
  simp only [fixed_steps,Faces.along,List.map_map,rendered,Function.comp_def,real_read]

theorem one_saved (u : l.length=4) (b : Silent F l)
    (t : Connected (l++[e])) (n : ¬Constant F) (x : State) :
    minutes (saveLast (Faces.along l) (wire (loc e))) x + yes (people F x)=basic x := by
  by_cases i : x.total=.b
  · have j : true∉execute (fill x) (fixed (Faces.along l)) ↔ people F x=true := by
      rw [match_path,saved,early_silent i,member i t b n]
    rw [minutes,ite_eq_left i,shortcut]
    split
    next h =>
      have a := Bool.eq_false_iff.mpr (fun r => j.mpr r h)
      simp [fixed_steps,Faces.along,u,basic,i,a,yes]
    next h => simp [fixed_steps,Faces.along,u,basic,i,j.mp h,yes]
  have z := Bool.eq_false_iff.mpr (fun h : people F x=true => i (lives.mp h).1)
  simp [minutes,basic,yes,i,z]

theorem realize (k : CanSave F) (n : ¬Constant F) :
    ∃ s, Single s ∧ Relays s ∧ ∀ x, minutes s x+yes (people F x)=basic x := by
  obtain ⟨l,e,u,b,t⟩ := k
  exact ⟨_,only_single (all_one _) (face_question e).1,resume t,one_saved u b t n⟩

end Xinghan.Marked.Listen.Hear.Prior
