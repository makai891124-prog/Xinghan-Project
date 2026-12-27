import ThirteenCorners

/-! 对任意三个顶点证明整数计数沿面延续。第三点的所有读数都保留为命题。 -/
namespace Xinghan.Joint
open Classical

variable {x y z : Passage}

local macro "front_end " v:ident " by " g:term:max " and " p:term:max : tactic =>
  `(tactic| first
    | exact Window.la_at $v $g | exact Window.lb_at $v $g
    | exact Window.lc_at $v $g | exact Window.ld_at $v $g
    | exact Window.front_ra $v $g $p | exact Window.front_rd $v $g $p
    | exact Window.outA_at $v $g | exact Window.outD_at $v $g
    | exact Window.inA_at $v $g | exact Window.inD_at $v $g)

local macro "back_end " v:ident " by " g:term:max " and " p:term:max : tactic =>
  `(tactic| first
    | exact Window.la_at $v $g | exact Window.lb_at $v $g
    | exact Window.lc_at $v $g | exact Window.ld_at $v $g
    | exact Window.back_ra $v $g $p | exact Window.back_rd $v $g $p
    | exact Window.outA_at $v $g | exact Window.outD_at $v $g
    | exact Window.inA_at $v $g | exact Window.inD_at $v $g)

set_option maxHeartbeats 46000000 in
theorem Passage.advance (meet : x.triangle y z) (channel : x.mark y) :
    x.follows y z := by
  unfold mark at channel
  rcases channel with ⟨⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩
  all_goals
    apply Passage.replaceEnds meet
      (by front_end ma by meet.1.1.1 and meet.1.1.2.2.1) (by back_end mb by meet.1.1.2.1 and meet.1.1.2.2.2.1)
      (by front_end na by meet.2.1.1.1 and meet.2.1.1.2.2.1) (by back_end nb by meet.2.1.1.2.1 and meet.2.1.1.2.2.2.1)
    clear meet ma mb na nb
    simp [Passage.follows,Passage.triangle,Passage.step,Passage.good,Passage.third,Passage.next,
      Window.link,Window.mixed,Window.overlap,Window.walk,Window.wideOut,Window.wideIn,
      Passage.mark,Window.la,Window.lb,Window.lc,Window.ld,Window.ra,Window.rd,
      Window.outA,Window.outD,Window.inA,Window.inD,
      Window.prevNonC,Window.prevBC,Window.prevAD,Window.nonD,Window.atD,
      Window.prevA,Window.prevC,Window.ac,Window.bd,Window.opened,Classical.em]
    all_goals
      first
      | grind (branches := 75) only
      | (try by_cases p : x.left.ad <;> simp [p]) <;>
        (try by_cases p : x.right.ad <;> simp [p]) <;>
        (try by_cases p : y.left.ad <;> simp [p]) <;>
        (try by_cases p : y.right.ad <;> simp [p]) <;>
        first
        | grind (branches := 100) only
        | by_cases s : z.left.ad <;> by_cases t : z.right.ad <;>
          simp [s,t] <;> grind (branches := 450) only

end Xinghan.Joint
