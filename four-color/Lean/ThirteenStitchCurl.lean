import ThirteenStitchFollow

/-! 消去有向边。没有指定读数的面上环量为零。 -/

namespace Xinghan.Joint.Stitch

open Xinghan.Joint.Fourteen (gap off)

open Xinghan.Joint.Offset (Tape sparse root edge)


variable {x y z : Tape}

open Classical

noncomputable def weight (x y : Tape) : Int :=
  (if arrow x y then 1 else 0) - (if arrow y x then 1 else 0)

theorem reverse_weight (x y : Tape) : weight x y = -weight y x := by
  unfold weight
  omega

theorem curl (c : face x y z) (s : safe x y z) :
    weight x y + weight y z + weight z x = 0 := by
  have a := follow c s
  have b := follow c.turn s.turn
  have d := follow c.turn.turn s.turn.turn
  have e := follow c.rev s.rev
  have f := follow c.rev.turn s.rev.turn
  have g := follow c.rev.turn.turn s.rev.turn.turn
  unfold weight
  grind only

end Xinghan.Joint.Stitch
