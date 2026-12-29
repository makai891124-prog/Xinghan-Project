import FifteenTripleResponse

/-!
同一组共用边上的点只算一次。三个点数留下总和与后两根线的差，两个量都在三元循环群中。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

open Mode

def adjust (u w y : P) := live (u+(w+y)) (w + -y)

def adjustment (v : Star E) (d : E → P) := adjust (d v.1) (d v.2.1) (d v.2.2)

theorem formula_shift (u w y x h : P) :
    u*x + (w*(x+h) + y*(x+ -h)) =
      (u+(w+y))*x + (w + -y)*h := by
  rw [distpr,distpr,distp,distp,distp,twist (w*x),assocp,negmul]
  rw [timesp y (-h),negmul,timesp h]
  simp only [assocp]

omit [DecidableEq E] in
theorem adjusted (p : passes v c) (d : E → P) :
    weight (legs v) d c = amp (adjustment v d) (c v.1) (c v.2.1 + -c v.1) := by
  rw [passes,sum_zero_iff] at p
  obtain ⟨_,hy,hw⟩ := direction _ _ _ p
  simp only [legs,weight,mul1,← exp_add,adjustment,adjust,amp,← formula_shift,hy,hw]

omit [DecidableEq E] in
theorem assign (v : Star E) (d c : E → P) (m : Mode) :
    weight (legs v) d c * response v m c = response v (both (adjustment v d) m) c := by
  by_cases p : passes v c
  · simp only [response,evaluate_both,adjusted p d,massoc]
  have k : ¬Proper [v] c := fun h => p (h v (by simp))
  simp only [response,test_bad _ _ k,mul0]

theorem observe (n : (legs v).Nodup) (d : E → P) (m : Mode) :
    read (legs v) (response v m) d = trace3 (both (adjustment v d) m) := by
  rw [← read_weight _ n]
  have h : (fun c => weight (legs v) d c * response v m c) =
      response v (both (adjustment v d) m) := funext fun c => assign v d c m
  rw [h,bare_trace n]

end Xinghan.Marked.Triple
