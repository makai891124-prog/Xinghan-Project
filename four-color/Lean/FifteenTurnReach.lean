import FifteenTurnStaple
import FifteenTurnBaseOne
import FifteenTurnBaseTwo
import FifteenTurnBaseThree
import FifteenTurnBaseFive
import FifteenTurnCycle24

/-!
核验五张固定起始表。每往前加一轮完整的二十四个方向，便多容纳三次变化，最后一次与后继表共享一个方向。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

set_option maxRecDepth 5000

theorem dialOne : Keeps 1 (canvas baseOne) :=
  final baseOne_at_0 (by decide +kernel)

theorem dialTwo : Keeps 2 (canvas baseTwo) := by
  refine used_next ?_ ?_ ?_
  · exact baseTwo_at_0
  · decide +kernel
  exact prefix_new (M:=(canvas baseTwo).drop 8 |>.take 1)
    (final (L:=(canvas baseTwo).drop 9) baseTwo_at_9 (by decide +kernel))

theorem dialThree : Keeps 3 (canvas baseThree) := by
  refine used_next ?_ ?_ ?_
  · exact baseThree_at_0
  · decide +kernel
  refine used_next ?_ ?_ ?_
  · exact baseThree_at_8
  · decide +kernel
  refine final ?_ (by decide +kernel)
  exact baseThree_at_16

theorem dialFive : Keeps 5 (canvas baseFive) := by
  refine used_next ?_ ?_ ?_
  · exact baseFive_at_0
  · decide +kernel
  refine used_next ?_ ?_ ?_
  · exact baseFive_at_8
  · decide +kernel
  refine used_next ?_ ?_ ?_
  · exact baseFive_at_16
  · decide +kernel
  refine used_next ?_ ?_ ?_
  · exact baseFive_at_24
  · decide +kernel
  refine final ?_ (by decide +kernel)
  exact baseFive_at_32

theorem cycle_two : Keeps 2 (canvas cycle24) := by
  refine used_next ?_ ?_ ?_
  · exact cycle24_at_0
  · decide +kernel
  refine final ?_ (by decide +kernel)
  exact cycle24_at_8

theorem cycle_three (f : List Frame) (u : Keeps n (canvas (pivot::f))) :
    Keeps (n+3) (canvas (cycle24++pivot::f)) := by
  refine used_next ?_ ?_ ?_
  · exact cycle24_at_0
  · simp [canvas,show cycle24.length=24 by rfl]
    omega
  refine used_next ?_ ?_ ?_
  · exact cycle24_at_8
  · simp [canvas,show cycle24.length=24 by rfl]
    omega
  refine used_next ?_ ?_ ?_
  · exact cycle24_at_16
  · simp [canvas,show cycle24.length=24 by rfl]
    omega
  exact u

end Xinghan.Marked.Listen.Hear.Census.Turn
