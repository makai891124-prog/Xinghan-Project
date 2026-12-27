import ThirteenSignalMark

/-! 展开第三对谓词。两端与第三点仍是变量，三条边用同三份观测。 -/

namespace Xinghan.Joint.Fifteen

variable {a b c : Log}

set_option maxHeartbeats 85000000 in
set_option maxRecDepth 3500 in
theorem Log.gamma_divide (h : a.face b c) (t : a.gamma ∧ b.rev.barGamma) :
    a.divide b c := by
  simp only [gamma,barGamma,rev] at t
  rcases t with ⟨r|r|r|r|r,s|s|s|s|s|s|s|s|s⟩
  all_goals simp only [divide,mark,forward,alpha,barAlpha,beta,barBeta,gamma,barGamma,
    face,valid,edge,Phase.stable,Phase.beside,
    Strip.allowed,Strip.clear,Strip.one,Strip.two,Strip.three,side,mid,
    Phase.first,Phase.last,Phase.inward,Sight.d,Sight.ac,rev] at *
  all_goals grind (branches := 7000) only

end Xinghan.Joint.Fifteen
