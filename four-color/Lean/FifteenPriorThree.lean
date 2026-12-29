import FifteenPriorOpposite

/-!
有且只有 137、140、143 号不可能四问交卷。这三张答卷都只有一份记忆。存在一套办法能让某个输入提前交卷，这套办法仍然要保证所有输入都能恢复全部单点回答。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}
variable {W : Weights}

def excluded (x : State) := rank x=137 ∨ rank x=140 ∨ rank x=143

theorem exceptions (i : x.total=P.b) : Plain (picture x) ↔ excluded x := by
  rw [fixed_axes (displays i)]
  constructor
  · rintro ⟨m,j,k⟩
    simp only [excluded,rank,i,m,j,k]
    cases x.core <;> decide
  intro u
  have v := Listen.unrank x
  rcases u with c|c|c <;> rw [c] at v <;> rw [← v] <;> exact ⟨rfl,rfl,rfl⟩

theorem four_iff (h : Second d) :
    (∃ s,Single s ∧ Relays s ∧ (execute d s).length=4) ↔ ¬excluded (save d) := by
  have k : ¬Constant (picture (save d)) := (detected _).mp ⟨_,displays h⟩
  rw [← exceptions h,← ready k,← exactly k]
  constructor
  · rintro ⟨s,i,j,t⟩
    exact may_save i j h (by omega)
  intro u
  obtain ⟨s,i,j,t⟩ := realize u k
  refine ⟨s,i,j,?_⟩
  have f := t (save d)
  have e : execute (fill (save d)) s=execute d s := same_answers (saved _) s
  have m : people (picture (save d)) (save d)=true := lives.mpr (displays h)
  unfold Second at h
  rw [minutes,ite_eq_left h,e,m,basic,ite_eq_left h] at f
  simp only [yes,ite_true] at f
  omega

theorem each_lonely (i : x.total=P.b) (h : excluded x) :
    cards (people (picture x))=1 := by
  have k := (exceptions i).mpr h
  rw [count_none k]
  exact (zero_arms k).mp ⟨x,displays i,fun _ t => Faces.fixed k t (displays i)⟩

theorem three_only (i : Single s) (j : Relays s) (h : Second d)
    (t : excluded (save d)) : 5≤(execute d s).length := by
  have u := four_needed i j h
  have a : (execute d s).length≠4 := fun a => (four_iff h).mp ⟨s,i,j,a⟩ t
  omega

end Xinghan.Marked.Listen.Hear.Prior
