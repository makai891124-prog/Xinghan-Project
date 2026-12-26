import WheelExample
import SmallWheel

namespace Xinghan.WheelExample

open Xinghan.Reduction Xinghan.WheelPlanar V

def wheelGraph : Graph (Option V) where
  edge := wheel
  symm := by
    rintro (_|i) (_|j) h
    · exact h
    · trivial
    · trivial
    · exact Or.symm h
  irr := by
    rintro (_|i) h
    · exact h
    · exact h.elim (Ne.symm (cycle_ne i).1) (Ne.symm (cycle_ne i).1)

def vertices : List (Option V) := [none, some p, some q, some r, some s, some t]

theorem wheel_table (i : Option V) : i ∈ vertices := by
  cases i with
  | none => simp [vertices]
  | some j => cases j <;> simp [vertices]

theorem wheel_support : Supports wheelGraph vertices :=
  ⟨by simp [vertices], fun i j _ => ⟨wheel_table i,wheel_table j⟩⟩

theorem wheel_two : TwoOthers wheelGraph none := by
  rintro (_|i) hi
  · exact (hi rfl).elim
  refine ⟨some (next i),some (prev i),?_⟩
  rintro (_|j) e
  · exact .inl rfl
  · have h : E i j := e
    rcases neighbors (Or.inl h) with eq | eq
    · exact .inr (.inl (congrArg some eq))
    · exact .inr (.inr (congrArg some eq))

/-- 与前述五步换色例中定义完全相同的轮图。 -/
theorem wheel_planar : Planar wheelGraph :=
  two_others_planar wheel_support (by simp [vertices]) wheel_two

end Xinghan.WheelExample
