import ThirteenAdCycles

/-! 取有效的外侧 AD 邻点，限制自由 BC 端点的邻色。 -/

namespace Xinghan.Joint

open Classical

def Frame.gateBC (s : Frame) := s.mobileBC ∧ ¬s.side

structure ViewPair.OnArc (i k m : ViewPair) : Prop where
  tri : i.triangle k m
  left : i.now.mobileBC
  right : k.now.mobileBC
  outer : m.now.anchoredAD
  side : ¬m.now.side

variable {i k m : ViewPair}

theorem ViewPair.OnArc.symm (t : i.OnArc k m) : k.OnArc i m :=
  ⟨ViewPair.symm t.tri,t.right,t.left,t.outer,t.side⟩

theorem ViewPair.OnArc.out_neighbor (t : i.OnArc k m) (edge : i.mid.gateBC) :
    k.mid.gateBC ∨ k.mid.la ∨ k.mid.ld := by
  obtain ⟨p,a,b,c,d⟩ := t
  simp only [triangle,step,valid,next,witness,swap,Frame.mobileBC,Frame.gateBC,
    Frame.anchoredAD,Frame.disjoint,Frame.la,Frame.ld,
    Frame.mixed,Frame.link,Frame.good,Frame.exclude,Frame.prevNonC,Frame.prevBC,Frame.prevAD,
    Frame.prevA,Frame.prevC,Frame.root,Frame.nonD,Frame.roam,Frame.ac,Frame.bd,Frame.ad,
    Frame.bc] at *
  grind only

end Xinghan.Joint
