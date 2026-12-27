import ThirteenWindow

/-! 对任意三个顶点证明整数计数沿面延续。第三点的所有读数都保留为命题。 -/
namespace Xinghan.Joint
open Classical

variable {x y z : Gate}

local macro "gate_left " v:ident " by " g:term:max : tactic =>
  `(tactic| first
    | exact Window.la_at $v $g | exact Window.lb_at $v $g
    | exact Window.lc_at $v $g | exact Window.ld_at $v $g
    | exact Window.ra_at $v $g | exact Window.rd_at $v $g
    | exact Window.outA_at $v $g | exact Window.outD_at $v $g
    | exact Window.inA_at $v $g | exact Window.inD_at $v $g)

local macro "gate_right " v:ident " by " g:term:max : tactic =>
  `(tactic| first
    | exact Frame.la_at $v $g | exact Frame.lb_at $v $g
    | exact Frame.lc_at $v $g | exact Frame.ld_at $v $g
    | exact Frame.ra_at $v $g | exact Frame.rd_at $v $g)

set_option maxHeartbeats 35000000 in
theorem Gate.advance (meet : x.triangle y z) (channel : x.mark y) :
    x.follows y z := by
  unfold mark at channel
  rcases channel with ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩|⟨ma,mb⟩|⟨ma,mb⟩,⟨na,nb⟩|⟨na,nb⟩|⟨na,nb⟩⟩ |
    ⟨⟨ma,mb⟩,⟨na,nb⟩⟩
  all_goals
    apply Gate.replaceEnds meet
      (by gate_left ma by meet.1.1.1) (by gate_right mb by meet.1.1.2.1)
      (by gate_left na by meet.2.1.1.1) (by gate_right nb by meet.2.1.1.2.1)
    clear meet mb nb
    simp [Gate.follows,Gate.triangle,Gate.step,Gate.good,Gate.third,Gate.next,
      Window.link,Window.mixed,Window.overlap,Window.walk,
      Frame.link,Frame.mixed,Frame.good,Gate.mark,
      Window.la,Window.lb,Window.lc,Window.ld,Window.ra,Window.rd,
      Window.outA,Window.outD,Window.inA,Window.inD,
      Frame.la,Frame.lb,Frame.lc,Frame.ld,Frame.ra,Frame.rd,
      Window.prevNonC,Window.prevBC,Window.prevAD,Window.nonD,Window.atD,
      Window.prevA,Window.prevC,Window.ac,Window.bd,Window.opened,
      Frame.prevNonC,Frame.prevBC,Frame.prevAD,Frame.nonD,Frame.prevA,Frame.prevC,
      Frame.root,Frame.roam,Frame.bd,Frame.ac,Frame.ad,Frame.bc,Classical.em] at ma na ⊢
    all_goals
      first
      | grind (branches := 70) only
      | by_cases m : x.left.ad <;> by_cases n : y.left.ad <;>
        by_cases k : z.left.ad <;> simp [m,n,k] at ma na ⊢ <;>
        first
         | grind (branches := 110) only
         | by_cases r : z.right.b <;> by_cases s : z.left.near <;>
           simp [r,s] <;> grind (branches := 340) only

end Xinghan.Joint
