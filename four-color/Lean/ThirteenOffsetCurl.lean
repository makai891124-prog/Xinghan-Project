import ThirteenOffsetFollow

/-! 对三角形循环读与反读，每个有向标记都有唯一同端反向标记。 -/

namespace Xinghan.Joint.Offset

open Xinghan.Joint.Fourteen (gap off)


variable {x y z : Tape}

theorem edge.flip (h : edge x y) : edge y x := by
  simp only [edge,clear,separated] at *
  grind only

theorem face.turn (h : face x y z) : face y z x :=
  ⟨h.b,h.c,h.a,h.e,h.f,h.d⟩

theorem face.rev (h : face x y z) : face x z y :=
  ⟨h.a,h.c,h.b,h.f.flip,h.e.flip,h.d.flip⟩


open Classical

noncomputable def weight (x y : Tape) : Int :=
  (if arrow x y then 1 else 0) - (if arrow y x then 1 else 0)

theorem reverse_weight (x y : Tape) : weight x y = -weight y x := by
  unfold weight
  omega

theorem curl (c : face x y z) :
    weight x y + weight y z + weight z x = 0 := by
  have a := follow c
  have b := follow c.turn
  have d := follow c.turn.turn
  have e := follow c.rev
  have f := follow c.rev.turn
  have g := follow c.rev.turn.turn
  unfold weight
  grind only

end Xinghan.Joint.Offset
