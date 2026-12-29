import FifteenPriorTest

/-!
若一次真实运行能在四问内恢复答卷，整个相同答卷的记忆簇同时早停，反过来也只可能是这一簇。它的两侧必须分别连通。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}

theorem early_silent (t : x.total=.b) :
    true∉rendered x l ↔ Silent (picture x) l := by
  simp [rendered,Silent,edge_read _ (displays t)]

theorem complete (rel : Relays s) (a : Second d)
    (b : execute d s=rendered (save d) l)
    (c : ∀ b : Table,rendered (save d) l=rendered (save b) l → execute d s=execute b s)
    (u : true∉execute d s) (h : e.read (picture (save d))=true) :
    Connected (l++[e]) := by
  have q := (early_silent (l:=l) a).mp (by rwa [← b])
  apply exact_hit.mp
  intro x m
  by_cases z : ∃ j∈l,lamp (label j) x=true
  · obtain ⟨r,v,k⟩ := z
    exact ⟨r,List.mem_append_left _ v,k⟩
  have a1 : rendered (save d) l=rendered (save (fill x)) l := by
    rw [saved,rendered,rendered]
    apply List.map_congr_left
    intro i j
    have t : lamp (label i) x=false := Bool.eq_false_iff.mpr (fun t => z ⟨i,j,t⟩)
    rw [edge_read _ (displays a),q i j,t]
  have r := rel _ _ a (by rwa [Second,saved]) (c _ a1)
  rw [saved] at r
  have f := r _ (face_question e).1
  rw [(face_question e).2,edge_read _ (displays a),h] at f
  exact ⟨e,List.mem_append_right _ List.mem_cons_self,f.symm⟩

theorem may_save (i : Single s) (j : Relays s) (a : Second d)
    (k : (execute d s).length≤4) : CanSave (picture (save d)) := by
  obtain ⟨l,h,m⟩ := route i d
  obtain ⟨e,w⟩ := bright ((detected _).mp ⟨_,displays a⟩)
  have t := short_dark i j a k
  have n := four_needed i j a
  refine ⟨l,e,?_,(early_silent a).mp (by rwa [← h]),complete j a h m t w⟩
  simpa [h,rendered] using Nat.le_antisymm k n

theorem all_or_none (i : Single s) (j : Relays s) (h : Mean.early s x=true) :
    Mean.early s=people (picture x) := by
  funext y
  apply Bool.eq_iff_iff.mpr
  refine ⟨subset_word i j h _,?_⟩
  intro k
  obtain ⟨u,v⟩ := early_iff.mp h
  have t := lives.mp k
  have q : y.total=P.b := t.1
  have a : x.total=P.b := by rwa [Second,saved] at u
  have e : execute (fill y) s=execute (fill x) s := by
    apply same_log i
    intro p f
    rw [actual,actual,saved,saved]
    exact covered t (displays a) p (by omega)
  exact early_iff.mpr ⟨by rwa [Second,saved],by rw [e];exact v⟩

end Xinghan.Marked.Listen.Hear.Prior
