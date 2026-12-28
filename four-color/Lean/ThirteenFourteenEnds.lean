import ThirteenFourteenTail

/-! 第十帧两点同在 BD，若第十四帧同在 AD，则第十三帧撞 A。第十帧同在 AC 而第十四帧同在 BC，则第十一帧撞 A。 -/

namespace Xinghan.Joint.Fourteen


variable {f g h : Signal}

theorem Tail.at_thirteen (x : Tail f) (a : ¬(f 2 ∨ f 3)) (b : f 9 ∨ f 10) :
    off (f 11) (f 12) (f 13) := by
  have m := x.second
  have e : gap (f 9) (f 10) (f 11) := x.sparse 9 (by omega) (by omega)
  simp only [off,gap] at *
  grind only

theorem Tail.at_eleven (x : Tail f) (a : f 2 ∨ f 3) (b : ¬(f 9 ∨ f 10)) :
    off (f 9) (f 10) (f 11) := by
  have m := x.second
  have e : gap (f 11) (f 12) (f 13) := x.sparse 11 (by omega) (by omega)
  simp only [off,gap] at *
  grind only

theorem Line.ends (x : Tail f) (y : Tail g) (xy : Line f g) : limits (read f) (read g) := by
  simp only [limits,read,Read.a,Read.k,off]
  constructor
  · rintro ⟨a,p,w⟩
    have b : gap (g 2) (g 3) (g 4) := y.sparse 2 (by omega) (by omega)
    unfold gap at b
    exact xy.blank 11 (by omega) (by omega) ⟨x.at_thirteen (by grind only) (by grind only),
      y.at_thirteen (by grind only) (by grind only)⟩
  rintro ⟨m,n,w⟩
  have u : gap (f 8) (f 9) (f 10) := x.sparse 8 (by omega) (by omega)
  have v : gap (g 8) (g 9) (g 10) := y.sparse 8 (by omega) (by omega)
  unfold gap at u v
  exact xy.blank 9 (by omega) (by omega) ⟨x.at_eleven (.inr m) (by grind only),y.at_eleven (.inl n) (by grind only)⟩

theorem Line.check (x : Tail f) (y : Tail g) (xy : Line f g) :
    beside (read f) (read g) :=
  ⟨xy.disj,xy.light,xy.ends x y,xy.flip.ends y x⟩

end Xinghan.Joint.Fourteen
