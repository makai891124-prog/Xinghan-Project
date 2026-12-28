import ThirteenFourteenClip

/-! 按第 4 帧起读。只留从 C、B 初值到第 9 步的 D 信号，前四帧可以省去。 -/

namespace Xinghan.Joint.Fourteen


structure Tail (f : Signal) : Prop where
  sparse : ∀ i, 2 ≤ i → i ≤ 11 → gap (f i) (f (i+1)) (f (i+2))
  second : (f 2 ∨ f 3) ↔ (f 12 ∨ f 13)

structure Line (f g : Signal) : Prop where
  red : ∀ i, 2 ≤ i → i ≤ 10 → ¬(f i ∧ g i)
  blank : ∀ i, 2 ≤ i → i ≤ 11 →
    ¬(off (f i) (f (i+1)) (f (i+2)) ∧ off (g i) (g (i+1)) (g (i+2)))

variable {f g h : Signal}

theorem Clip.tail (c : Clip f) : Tail f :=
  ⟨fun i _ h => c.sparse i (by omega),c.second⟩

theorem Side.line (s : Side f g) : Line f g :=
  ⟨fun i _ h => s.red i (by omega),fun i _ h => s.blank i (by omega)⟩

theorem Tail.ok (x : Tail f) (n : ¬(f 2 ∧ f 10)) : (read f).ok :=
  ⟨x.sparse 2 (by omega) (by omega),
    x.sparse 3 (by omega) (by omega),
    x.sparse 4 (by omega) (by omega),
    x.sparse 5 (by omega) (by omega),
    x.sparse 6 (by omega) (by omega),
    x.sparse 7 (by omega) (by omega),
    x.sparse 8 (by omega) (by omega),n⟩

theorem Line.disj (xy : Line f g) : disjoint (read f) (read g) :=
  ⟨xy.red 2 (by omega) (by omega),
    xy.red 3 (by omega) (by omega),
    xy.red 4 (by omega) (by omega),
    xy.red 5 (by omega) (by omega),
    xy.red 6 (by omega) (by omega),
    xy.red 7 (by omega) (by omega),
    xy.red 8 (by omega) (by omega),
    xy.red 9 (by omega) (by omega),
    xy.red 10 (by omega) (by omega)⟩

theorem Line.light (xy : Line f g) : clear (read f) (read g) :=
  ⟨xy.blank 2 (by omega) (by omega),
    xy.blank 3 (by omega) (by omega),
    xy.blank 4 (by omega) (by omega),
    xy.blank 5 (by omega) (by omega),
    xy.blank 6 (by omega) (by omega),
    xy.blank 7 (by omega) (by omega),
    xy.blank 8 (by omega) (by omega)⟩

theorem Line.flip (xy : Line f g) : Line g f :=
  ⟨fun i lo hi e => xy.red i lo hi e.symm,fun i lo hi e => xy.blank i lo hi e.symm⟩

end Xinghan.Joint.Fourteen
