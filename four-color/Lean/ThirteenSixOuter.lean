import ThirteenSixEdge

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


set_option maxHeartbeats 2400000 in
theorem ViewPair.adb (h : x.patch y z) (a : x.now.la) (d : y.now.ld) (b : z.now.lb) :
    -2 ≤ x.six y z ∧ x.six y z ≤ 2 ∧
    (x.six y z = 2 ∨ x.six y z = -2 → z.mid.rootD) := by
  rw [six_outer h (.inl a.1) (.inr d.1) (.inl b.1)]
  simp only [rise,show x.now.fixedAD from .inl a,show y.now.fixedAD from .inr d,b.1,ite_true]
  have p := Frame.la_at a h.1.1
  have q := Frame.ld_at d h.2.1.1
  have r := Frame.lb_at b h.2.2.1.1
  rw [propext (iff_false_intro h.2.2.1.2.2.1)] at r
  cases x; cases y; cases z
  simp only at p q r
  subst_vars
  clear a d b
  simp [patch,outside,route,traverse,leg,localMark,correction,reverseBC,restore,cross,leftBank,
    rightBank,east,west,north,south,swap,witness,Frame.link,Frame.mixed,Frame.good,Frame.disjoint,
    Frame.exclude,Frame.la,Frame.lb,Frame.lc,Frame.ld,Frame.ra,Frame.rd,Frame.prevNonC,
    Frame.prevBC,Frame.prevAD,Frame.nonD,Frame.prevA,Frame.prevC,Frame.root,Frame.roam,Frame.bd,
    Frame.ac,Frame.ad,Frame.bc,Frame.rootA,Frame.rootD,Frame.insideBC,riseB,unitOf] at h ⊢
  grind (branches := 2500) only

set_option maxHeartbeats 2400000 in
theorem ViewPair.adc (h : x.patch y z) (a : x.now.la) (d : y.now.ld) (b : z.now.lc) :
    x.six y z = 0 := by
  rw [six_outer h (.inl a.1) (.inr d.1) (.inr b.1)]
  simp only [rise,show x.now.fixedAD from .inl a,show y.now.fixedAD from .inr d,b.1,b.2,ite_true,ite_false]
  have p := Frame.la_at a h.1.1
  have q := Frame.ld_at d h.2.1.1
  have r := Frame.lc_at b h.2.2.1.1
  rw [propext (iff_false_intro h.2.2.1.2.2.1)] at r
  cases x; cases y; cases z
  simp only at p q r
  subst_vars
  clear a d b
  simp [patch,outside,route,traverse,leg,localMark,correction,reverseBC,restore,cross,leftBank,
    rightBank,east,west,north,south,swap,witness,Frame.link,Frame.mixed,Frame.good,Frame.disjoint,
    Frame.exclude,Frame.la,Frame.lb,Frame.lc,Frame.ld,Frame.ra,Frame.rd,Frame.prevNonC,
    Frame.prevBC,Frame.prevAD,Frame.nonD,Frame.prevA,Frame.prevC,Frame.root,Frame.roam,Frame.bd,
    Frame.ac,Frame.ad,Frame.bc,Frame.rootA,Frame.insideBC,riseC,unitOf] at h ⊢
  grind (branches := 2500) only

end Xinghan.Joint
