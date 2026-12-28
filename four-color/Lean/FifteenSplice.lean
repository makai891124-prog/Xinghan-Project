import FifteenExtension

/-!
双面拼接的代数部分。unique_joint 与 joint_euler 在真实的三十个端口上。
这里把球面切除的欧拉数变化作为明确的整数账目输入，并核对有理函数及复合。
尚未在 Lean 中把任意嵌入泡沫的切除操作实现为拓扑对象。
-/

namespace Xinghan.Marked

theorem join_sphere (m : Int) : m + (1 + 1) - 2 = m := by omega

theorem join_missing (m : Int) (b : Bool) :
    2*m + (1+1) - (if b then 2 else 0) =
      2*(m + (if b then 0 else 1)) := by cases b <;> simp <;> omega

theorem char_alternant {R : Type} [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2] (x y z : R) :
    x*x*y + x*x*z + y*y*x + y*y*z + z*z*x + z*z*y =
    (x+y)*(x+z)*(y+z) := by grind

theorem char_disjoint {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 2]
    {x y : R} (h : x ≠ y) : x+y ≠ 0 := by grind

theorem single_block {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 2]
    {x y z : R} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    (x*x*y + x*x*z + y*y*x + y*y*z + z*z*x + z*z*y) /
    ((x+y)*(x+z)*(y+z)) = 1 := by
  rw [char_alternant]
  have u := char_disjoint a
  have v := char_disjoint b
  have w := char_disjoint c
  grind

theorem single_edge {R : Type} [Lean.Grind.Field R] (m : R)
    {y z : R} (h : y+z ≠ 0) :
    m*y/(y+z) + m*z/(y+z) = m := by grind

inductive Joining (R : Type) [Lean.Grind.Field R] where
  | stop
  | vertex (next : Joining R)
  | edge (y z : R) (ok : y+z ≠ 0) (first second : Joining R)

def joined {R : Type} [Lean.Grind.Field R] : Joining R → R → R
  | .stop, m => m
  | .vertex u, m => joined u m
  | .edge y z _ u v, m => joined u (m*y/(y+z)) + joined v (m*z/(y+z))

theorem joined_sum {R : Type} [Lean.Grind.Field R] (u : Joining R) (m : R) :
    joined u m = m := by
  induction u generalizing m with
  | stop => rfl
  | vertex _ ih => exact ih m
  | edge y z h _ _ i j => rw [joined,i,j,single_edge _ h]

theorem joined_forest {R : Type} [Lean.Grind.Field R] (l : List (Joining R × R)) :
    (l.map fun t => joined t.1 t.2).sum = (l.map Prod.snd).sum := by
  simp only [joined_sum]

end Xinghan.Marked
