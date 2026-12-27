import ThirteenAdNoGate

/-! 余下的边只能在五级之间走一个单位，或者留在自由 AD 的子图里。 -/

namespace Xinghan.Joint

open Classical

def Frame.freeAD (s : Frame) := s.a ∧ s.d

noncomputable def Frame.fifth (s : Frame) : Int :=
  if s.la then 0 else if s.ld then 1 else if s.rd then 3 else if s.lc then 4 else 2

variable {i k m : ViewPair} {x y : Frame}

theorem ViewPair.OnArc.ad_together (t : i.OnArc k m) (a : i.mid.freeAD) :
    k.mid.freeAD := by
  obtain ⟨p,x,y,b,c⟩ := t
  simp only [triangle,step,valid,next,witness,swap,Frame.mobileBC,Frame.freeAD,
    Frame.anchoredAD,Frame.disjoint,Frame.mixed,Frame.link,Frame.good,Frame.exclude,
    Frame.prevNonC,Frame.prevBC,Frame.prevAD,Frame.prevA,Frame.prevC,Frame.root,
    Frame.nonD,Frame.roam,Frame.ac,Frame.bd,Frame.ad,Frame.bc] at *
  grind only


def Frame.neighbors (x y : Frame) :=
  (x.la → y.ld ∨ y.lc) ∧ (x.ld → y.la ∨ y.lb) ∧ (x.lc → y.rd ∨ y.la) ∧
  (x.lb → y.ld ∨ y.rd) ∧ (x.ra → y.rd)

theorem ViewPair.OnArc.neighbors (t : i.OnArc k m)
    (b : ¬k.mid.gateBC) : i.mid.neighbors k.mid := by
  obtain ⟨p,x,y,v,w⟩ := t
  simp only [triangle,step,valid,next,witness,swap,Frame.neighbors,Frame.mobileBC,
    Frame.anchoredAD,Frame.disjoint,Frame.mixed,Frame.gateBC,Frame.la,Frame.lb,
    Frame.lc,Frame.ld,Frame.ra,Frame.rd,Frame.link,Frame.good,Frame.exclude,
    Frame.prevNonC,Frame.prevBC,Frame.prevAD,Frame.prevA,Frame.prevC,Frame.root,
    Frame.nonD,Frame.roam,Frame.ac,Frame.bd,Frame.ad,Frame.bc] at *
  grind only

theorem Frame.five_step (hx : x.good) (hy : y.good) (l : x.link y)
    (a : ¬x.gateBC) (b : ¬y.gateBC) (u : ¬x.freeAD) (v : ¬y.freeAD)
    (n : x.neighbors y) (n' : y.neighbors x) :
    5 * x.gradient y + y.fifth - x.fifth = 1 ∨
    5 * x.gradient y + y.fifth - x.fifth = -1 := by
  simp only [gradient,unitOf,switchAC,switchD,fifth,neighbors,gateBC,freeAD,
    mobileBC,la,lb,lc,ld,ra,rd,link,good,roam,ad,bc] at *
  grind only

theorem Frame.no_free_turn (hx : x.good) (hy : y.good)
    (a : x.freeAD) (b : y.freeAD) : x.gradient y = 0 := by
  simp only [gradient,unitOf,switchAC,switchD,freeAD,mobileBC,la,lc,ld,rd,good,ad,bc] at *
  grind only

theorem ViewPair.OnArc.short (t : i.OnArc k m)
    (a : ¬i.mid.gateBC) (b : ¬k.mid.gateBC) (u : ¬i.mid.freeAD) :
    5 * i.mid.gradient k.mid + k.mid.fifth - i.mid.fifth = 1 ∨
    5 * i.mid.gradient k.mid + k.mid.fifth - i.mid.fifth = -1 :=
  Frame.five_step t.tri.1.1.2.1 t.tri.2.1.1.2.1 t.tri.1.2.1.2.1 a b u
    (fun z => u (t.symm.ad_together z)) (t.neighbors b) (t.symm.neighbors a)

end Xinghan.Joint
