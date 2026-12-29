import FifteenTaskWord

/-!
给出三个永远分不开的见证。不能认回每个原始点数，不能只改外线认全 243 种记忆，不能只问单点题认全第 2 组。
-/
namespace Xinghan.Marked.Listen.Hear.Task

open Q DASFoundations Tree Faces

variable {x y : State} {s : Physical} {d b : Table} {p : Probe} {n m : Nat}

def ActualPaper (s : Physical) :=
  ∀ d b : Table, execute d s=execute b s → ∀ e∈inner,d e=b e

def Wrapper (p : Probe) := ∀ e∈inner,p.inside e=.z
def Outer (s : Physical) := Each Wrapper s
def SecondExact (s : Physical) :=
  ∀ d b, Second d → Second b → execute d s=execute b s → All d b

theorem same_answers (h : save d=save b) (s : Physical) :
    execute d s=execute b s := by rw [shape_real,shape_real,h]

def corner := Listen.add (tick 3) (Listen.add (tick 4) (tick 6))

theorem impossible_raw (s : Physical) : ¬ActualPaper s := by
  have h : save corner=save bare := rfl
  intro t
  have e : P.a=P.z := t _ _ (same_answers h s) 3 (by decide)
  cases e

theorem no_change (h : Wrapper p) (d : Table) : save (Listen.add d p.inside)=save d := by
  apply same_save
  intro e a
  rw [Listen.add,h e a]
  exact zp _

theorem ends (f : Fixed d b) (h : Wrapper p) :
    high (askAt d p)=high (askAt b p) := by
  rw [askAt,askAt,recorded,recorded]
  apply congrArg high
  apply congrArg binary
  have a := (reading d p.cap3).symm
  have c := (reading b p.cap3).symm
  rw [reading,reading,no_change h,no_change h,a,c]
  exact f _

theorem impossible_outer (s : Physical) (p : Outer s) : ¬ Exact s := by
  have f : Fixed (tick 3) (tick 5) := by
    intro v
    rw [reading,reading]
    have t : answer (save (tick 3))=answer (save (tick 5)) := rfl
    rw [t]
  intro h
  have v := (all_iff _ _).mp (h _ _ (same_log p (fun _ t => ends f t)))
  have e : 130=232 := congrArg rank v
  omega

theorem impossible_single (s : Physical) (p : Single s) : ¬ SecondExact s := by
  have same : Faces.Same (back 92) (back 122) :=
    (dictionary (x:=back 92) (y:=back 122) rfl rfl).mpr rfl
  intro h
  have u : Second (fill (back 92)) := by rw [Second,saved];rfl
  have t : Second (fill (back 122)) := by rw [Second,saved];rfl
  have v : execute (fill (back 92)) s=execute (fill (back 122)) s := by
    apply same_log p
    intro q f
    rw [actual,actual,saved,saved]
    exact same q f
  have a := (all_iff _ _).mp (h _ _ u t v)
  rw [saved,saved] at a
  have e : 92=122 := congrArg rank a
  omega

end Xinghan.Marked.Listen.Hear.Task
