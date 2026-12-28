import FifteenJetMeasure

/-!
暗端的一、二点限制。用四元域线性求和，不枚举封口选择。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm

def line (x u : Jet) := u=(0,0) ∨ u=x
def axis (x : Q) (u : Jet) := u.2=0 ∨ u.2=x

theorem line_closed (x i j) (p : line x i) (q : line x j) : line x (add i j) := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> simp [line,add]

theorem axis_closed (x i j) (p : axis x i) (q : axis x j) : axis x (add i j) := by
  rcases p with p|p <;> rcases q with q|q <;> simp [axis,add,p,q]

theorem left_line (i) : line (b,1) (lval D i) := by
  refine extend (linear_left D i) (line_closed _) _ (single_add (μL D)) ?_
  simp only [colsL,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl|rfl|rfl)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

theorem right_line (j) : line (b,c) (rval j) := by
  refine extend (linear_right j) (line_closed _) _ (single_add μR) ?_
  simp only [colsR,List.mem_cons,List.not_mem_nil,or_false]
  rintro y (rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals first | exact .inl rfl | exact .inr rfl

theorem onLeft (i j) : axis c ((μL D).two (xL D i) (xL D j)) := by
  refine extend_two _ (linear_left D i) (linear_left D j) (axis_closed _) ?_
  simp only [colsL,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl|rfl|rfl) y (rfl|rfl|rfl|rfl)
  all_goals first | exact .inl rfl | exact .inr rfl


set_option maxHeartbeats 2500000 in
theorem onRight (i j) : axis 1 (μR.two (xR i) (xR j)) := by
  refine extend_two _ (linear_right i) (linear_right j) (axis_closed _) ?_
  simp only [colsR,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl|rfl|rfl|rfl|rfl) y (rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals first | exact .inl rfl | exact .inr rfl

end Xinghan.Marked.Contact.Span.Reach.Tangent
