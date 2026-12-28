import ThirteenFourteenEnds

/-! 若三角面在第十帧都不读 D，则第零帧也没有 D。在第二帧不能只用 A、B，所以第 2 帧必有 D。 -/

namespace Xinghan.Joint.Fourteen


variable {f g h : Signal}

theorem touch (x : Clip f) (y : Clip g) (z : Clip h)
    (a : Side f g) (b : Side g h) (c : Side h f) :
    f 2 ∨ g 2 ∨ h 2 ∨ f 10 ∨ g 10 ∨ h 10 := by
  have i := a.red 1 (by omega)
  have j := b.red 1 (by omega)
  have k := c.red 1 (by omega)
  have r := a.blank 0 (by omega)
  have t := b.blank 0 (by omega)
  have u := c.blank 0 (by omega)
  have p := x.first
  have q := y.first
  have s := z.first
  simp only [off, Nat.zero_add] at r t u
  grind only

theorem triangle (x : Clip f) (y : Clip g) (z : Clip h)
    (a : Side f g) (b : Side g h) (c : Side h f) :
    weight (read f) (read g) + weight (read g) (read h) + weight (read h) (read f) = 0 :=
  curl ⟨x.tail.ok x.ends_separate,y.tail.ok y.ends_separate,z.tail.ok z.ends_separate,
    a.line.check x.tail y.tail,b.line.check y.tail z.tail,c.line.check z.tail x.tail,
    touch x y z a b c⟩

end Xinghan.Joint.Fourteen
