import ThirteenAdResult

/-! A、D 两个相邻读数把三类第三点区分开。 -/

namespace Xinghan.Joint

open Classical

variable {i k m : ViewPair}

def Frame.transAD (x y : Frame) := x.la ∧ y.ld

noncomputable def Frame.deltaAD (x y : Frame) : Int :=
  unitOf (x.transAD y) - unitOf (y.transAD x)

theorem Frame.deltaAD_skew (x y : Frame) : x.deltaAD y = -y.deltaAD x := by
  unfold deltaAD
  omega

theorem ViewPair.free_third (t : i.triangle k m) (a : i.now.mobileBC)
    (b : k.now.mobileBC) (w : m.now.freeAD) (u : i.mid.la) : k.mid.ld := by
  simp only [triangle,step,valid,next,witness,swap,Frame.freeAD,Frame.mobileBC,
    Frame.disjoint,Frame.mixed,Frame.la,Frame.ld,Frame.link,Frame.good,Frame.exclude,
    Frame.prevNonC,Frame.prevBC,Frame.prevAD,Frame.prevA,Frame.prevC,Frame.root,
    Frame.nonD,Frame.roam,Frame.ac,Frame.bd,Frame.ad,Frame.bc] at *
  grind only

theorem ViewPair.inside_third (t : i.triangle k m) (a : i.now.mobileBC)
    (b : k.now.mobileBC) (w : m.now.root) (u : i.mid.la) (v : k.mid.ld) :
    m.mid.gateBC := by
  simp only [triangle,step,valid,next,witness,swap,Frame.gateBC,Frame.mobileBC,
    Frame.disjoint,Frame.mixed,Frame.la,Frame.ld,Frame.link,Frame.good,Frame.exclude,
    Frame.prevNonC,Frame.prevBC,Frame.prevAD,Frame.prevA,Frame.prevC,Frame.root,
    Frame.nonD,Frame.roam,Frame.ac,Frame.bd,Frame.ad,Frame.bc] at *
  grind only

theorem ViewPair.OnArc.balance_AD (t : i.OnArc k m)
    (a : ¬i.mid.gateBC) (b : ¬k.mid.gateBC) :
    i.mid.gradient k.mid = i.mid.deltaAD k.mid + (unitOf k.mid.la - unitOf i.mid.la) := by
  rw [gradient_cut t.tri t.left t.right]
  have u := (t.neighbors b).1
  have v := (t.symm.neighbors a).1
  have f := t.tri.1.1.2.1
  have g := t.tri.2.1.1.2.1
  clear t
  simp only [Frame.deltaAD,Frame.transAD,Frame.gateBC,Frame.cutAC,Frame.cutD,
    unitOf,Frame.la,Frame.ld,Frame.lc,Frame.good,Frame.ad,Frame.bc] at *
  grind only

end Xinghan.Joint
