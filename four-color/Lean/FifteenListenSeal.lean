import FifteenListenFuture

/-!
三线接口接回一个真实顶点。外面只看到一位亮灭，外线点表可以按全图一致的边名自由更改。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode

variable {E : Type} [DecidableEq E] {s : List E} {f : List (Star E)} {v : Star E}
variable {d c b : E → P}

/-- Close to one extra trivalent vertex. Only the three common dot counts vary. -/
def observe3 (m : Mode) (h : Star P) := trace3 (both (adjust h.1 h.2.1 h.2.2) m)

def testAt (s : List E) (f : List (Star E)) (v : Star E) (d : E → P) (h : Star P) :=
  score (f++[v]) (joinDots v s [] d bare h)

omit [DecidableEq E] in
theorem cap (p : Patch s f v) : Join s [] f [v] v := by
  refine ⟨p,⟨p.separate,?_⟩,by simp⟩
  cases v
  exact List.Perm.refl _

theorem empty (p : Patch s f v) (d : E → P) :
    summary [] [v] v d = live .z .z := by
  have ok : passes v (seed v) := by
    have k := realize p.separate .z (h:=.a) (by decide)
    exact k
  have t : Proper [v] (seed v) := by simpa only [Proper,List.mem_singleton,forall_eq] using ok
  rw [summary,Diamond.part_nil,test_ok _ _ t]
  rfl

theorem same_summary (h : ∀ x ∈ s, c x=d x) : summary s f v c = summary s f v d := by
  change pack _ (sample s f v c) = pack _ (sample s f v d)
  rw [same_reading h,Diamond.same_charge h]

theorem real3 (p : Patch s f v) (d : E → P) (h : Star P) :
    testAt s f v d h = observe3 (summary s f v d) h := by
  have w := cap p
  have j := w.left_agrees h d bare
  have e : adjustment v (joinDots v s [] d bare h) = adjust h.1 h.2.1 h.2.2 := by
    have q := w.actual_face h d bare
    change adjust (face v (joinDots v s [] d bare h)).1 (face v (joinDots v s [] d bare h)).2.1 (face v (joinDots v s [] d bare h)).2.2 = _
    rw [q]
  rw [testAt,glue w,e,same_summary j,empty p,observe3]
  cases summary s f v d <;> simp only [both,zp]

theorem zero_seen (h : Star P) : observe3 off h=0 := by
  simp [observe3,adjust,both,trace_off]

theorem shows (r j : P) (h : Star P) :
    observe3 (live r j) h = 1 ↔ hit r j h := by
  rw [observe3,adjust,both,traced]
  unfold hit
  split
  next m => exact iff_of_true rfl m
  next m => exact iff_of_false (Ne.symm one_nz) m

end Xinghan.Marked.Listen
