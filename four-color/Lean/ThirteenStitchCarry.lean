import ThirteenStitchTape

/-! 在三种分组读数不同的面上，指定顶点两次都在 BC。较早读到 C 会强制较晚读到 C。 -/

namespace Xinghan.Joint.Stitch

open Xinghan.Joint.Fourteen (gap off)

open Xinghan.Joint.Offset (Tape sparse root edge)


open Xinghan.Joint.Offset (clear separated)

variable {x y z : Tape}

def site (x y z : Tape) := scene x y z ∧ first x ∧ later x

set_option maxHeartbeats 1200000 in
theorem carries (c : face x y z) (p : site x y z) (h : x 4) : x 11 := by
  obtain ⟨a,b,d,e,f,g⟩ := c
  simp only [away,site,scene,apart,regular,sparse,near,far,first,later,root,
    edge,clear,separated,gap,off] at *
  grind (branches := 3500) only

def skip (x : Tape) := x 2 ∧ x 5 ∧ x 11 ∧ x 14
def safe (x y z : Tape) := scene x y z → ¬skip x ∧ ¬skip y ∧ ¬skip z

theorem safe.turn (s : safe x y z) : safe y z x :=
  fun a => let h := s a.turn.turn; ⟨h.2.1,h.2.2,h.1⟩

theorem safe.rev (s : safe x y z) : safe x z y :=
  fun a => let h := s a.rev; ⟨h.1,h.2.2,h.2.1⟩

end Xinghan.Joint.Stitch
