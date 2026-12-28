import ThirteenFourteenLaw

/-! 每张有向面上，顺向标记与反向标记数相等。没有给未出现的边指定通路。 -/

namespace Xinghan.Joint.Fourteen


open Classical

noncomputable def weight (x y : Read) : Int :=
  (if arrow x y then 1 else 0) - (if arrow y x then 1 else 0)

theorem reverse_weight (x y : Read) : weight x y = -weight y x := by
  unfold weight
  omega

theorem curl {x y z : Read} (c : corner x y z) :
    weight x y + weight y z + weight z x = 0 := by
  have a := follow c
  have b := follow c.turn
  have d := follow c.turn.turn
  have e := follow c.reverse
  have f := follow c.reverse.turn
  have g := follow c.reverse.turn.turn
  unfold weight
  grind only

end Xinghan.Joint.Fourteen
