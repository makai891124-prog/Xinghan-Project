import FifteenBranchLinear

/-!
把门和封边交错执行严格等于原先一次性对所有边求和。每次封边时这条边在以后的门里都不再出现。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}

omit [DecidableEq E] in
theorem multiply (v : Star E) (fs : List (Star E)) (c : E → P) :
    test (v :: fs) c = test fs c * test [v] c := by
  by_cases hv : passes v c
  · have s := test_ok [v] c (by simpa [Proper] using hv)
    rw [s,mul1]
    by_cases h : Proper fs c
    · rw [test_ok fs c h,test_ok _ c ((proper_cons _ _ _).mpr ⟨hv,h⟩)]
    rw [test_bad fs c h,test_bad _ c (fun a => h ((proper_cons _ _ _).mp a).2)]
  rw [test_bad [v] c (by simpa [Proper] using hv),mul0,
      test_bad _ c (fun a => hv ((proper_cons _ _ _).mp a).1)]

theorem off (h : Valid p) (hx : x ∉ closed p) (c : E → P) (i : P) :
    test (gates p) c = test (gates p) (put x i c) := by
  have eq : ∀ y ∈ closed p, put x i c y = c y := by
    intro y m
    exact put_off (fun a : y = x => hx (a ▸ m)) _ _
  by_cases v : Proper (gates p) c
  · rw [test_ok _ _ v,test_ok _ _ (proper_agrees h.covers (fun y m => (eq y m).symm) v)]
  rw [test_bad _ _ v,test_bad _ _ (fun w => v (proper_agrees h.covers eq w))]

theorem unpack (h : Valid p) (d : E → P) (r : Row E) :
    run p d r bare = read (closed p) (fun c => test (gates p) c * r c) d := by
  induction p generalizing r with
  | nil => exact (one_mul (r bare)).symm
  | cons a p ih =>
    cases a with
    | gate v =>
      rw [Valid] at h
      simp only [run,ih h.2,applyOp,gates,closed,multiply v (gates p),massoc]
    | close x =>
      rw [Valid] at h
      simp only [run,ih h.2,applyOp,gates,closed,read]
      have eq : (fun c => test (gates p) c *
          step (d x) (r (put x .z c)) (r (put x .a c)) (r (put x .b c))) =
          fun c => step (d x) (test (gates p) (put x .z c) * r (put x .z c))
            (test (gates p) (put x .a c) * r (put x .a c))
            (test (gates p) (put x .b c) * r (put x .b c)) := by
        funext c
        rw [← off h.2 h.1,← off h.2 h.1,← off h.2 h.1,step_scale]
      rw [eq]
      simp only [step,read_add,read_scale]

theorem exact_score (fs : List (Star E)) (d : E → P) :
    current (order fs) d bare = score fs d := by
  obtain ⟨h,k,m⟩ := schedule fs
  simp only [current,unpack h,start,k,m,mul1,score,Z]

end Xinghan.Marked.Branch
