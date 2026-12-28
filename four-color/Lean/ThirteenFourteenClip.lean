import ThirteenFourteenBalance

/-! 每一顶点的 D 时序。第一个窗口读第 0、10 帧的 D，第二个读第 4、14 帧的 BC。 -/

namespace Xinghan.Joint.Fourteen


abbrev Signal := Nat → Prop

def read (f : Signal) : Read := ⟨f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10⟩

structure Clip (f : Signal) : Prop where
  sparse : ∀ i ≤ 12, gap (f i) (f (i+1)) (f (i+2))
  first : f 0 ↔ f 10
  second : (f 2 ∨ f 3) ↔ (f 12 ∨ f 13)

structure Side (f g : Signal) : Prop where
  red : ∀ i ≤ 12, ¬(f i ∧ g i)
  blank : ∀ i ≤ 12, ¬(off (f i) (f (i+1)) (f (i+2)) ∧ off (g i) (g (i+1)) (g (i+2)))

variable {f g h : Signal}

theorem Clip.ends_separate (x : Clip f) : ¬ (f 2 ∧ f 10) :=
  fun e => (x.sparse 0 (by omega)).2.1 ⟨x.first.mpr e.2,e.1⟩

end Xinghan.Joint.Fourteen
