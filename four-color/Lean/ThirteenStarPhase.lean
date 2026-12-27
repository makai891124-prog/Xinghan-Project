import ThirteenStarBeat

/-! 从另一批中读邻点。绕本位点一圈，每从外侧进入一次便改变一次奇偶。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


def ViewPair.phase (z x : ViewPair) : Prop :=
  if x.now.bc then z.mid.rootA
  else if z.mid.lb then x.mid.bc
  else if z.mid.lc then x.mid.ad
  else if z.mid.rootA then x.mid.lc ∨ x.mid.insideBC ∧ x.now.d
  else x.now.d

set_option maxHeartbeats 2800000 in
theorem ViewPair.phase_ad (h : x.patch y z) (a : x.now.la) (d : y.now.ld) (b : z.now.lc) :
    z.phase x ↔ ¬ z.phase y := by
  have p := Frame.la_at a h.1.1
  have q := Frame.ld_at d h.2.1.1
  have r := Frame.lc_at b h.2.2.1.1
  rw [propext (iff_false_intro h.2.2.1.2.2.1)] at r
  cases x; cases y; cases z
  simp only at p q r
  subst_vars
  clear a d b
  simp [patch,outside,route,traverse,leg,reverseBC,swap,witness,Frame.link,Frame.mixed,Frame.good,Frame.disjoint,
    Frame.exclude,Frame.lb,Frame.lc,Frame.prevNonC,
    Frame.prevBC,Frame.prevAD,Frame.nonD,Frame.prevA,Frame.prevC,Frame.root,Frame.roam,Frame.bd,
    Frame.ac,Frame.ad,Frame.bc,Frame.rootA,Frame.insideBC,phase] at h ⊢
  grind (branches := 2400) only

set_option maxHeartbeats 4000000 in
theorem ViewPair.phase_bc (h : x.patch y z)
    (a : x.now.fixedAD) (b : y.now.lb) (c : z.now.lc) (root : y.mid.rootD) :
    (x.six y z = 2 → (z.phase x ↔ z.phase y)) ∧
    (x.six y z = 0 → (z.phase x ↔ ¬ z.phase y)) ∧
    (z.mid.insideBC → (x.six y z = 2 → x.now.a) ∧ (x.six y z = 0 → x.now.d)) := by
  have ad : x.now.ad := a.elim (fun k => .inl k.1) (fun k => .inr k.1)
  rw [six_inner h ad (.inl b.1) (.inr c.1)]
  simp only [rise,a,b.1,c.2,c.1,ite_true,ite_false]
  have q := Frame.lb_at b h.2.1.1
  have r := Frame.lc_at c h.2.2.1.1
  rw [propext (iff_false_intro h.2.1.2.2.1)] at q
  rw [propext (iff_false_intro h.2.2.1.2.2.1)] at r
  have p : x.now = ⟨True,False,False,False,False⟩ ∨
      x.now = ⟨False,False,False,True,False⟩ :=
    a.imp (fun k => Frame.la_at k h.1.1) (fun k => Frame.ld_at k h.1.1)
  clear a b c ad
  cases x; cases y; cases z
  simp only at p q r
  rcases p with p|p
  all_goals
    subst_vars
    simp [patch,outside,route,traverse,leg,reverseBC,swap,witness,Frame.link,Frame.mixed,Frame.good,Frame.disjoint,
    Frame.exclude,Frame.la,Frame.lb,Frame.lc,Frame.ld,Frame.prevNonC,
    Frame.prevBC,Frame.prevAD,Frame.nonD,Frame.prevA,Frame.prevC,Frame.root,Frame.roam,Frame.bd,
    Frame.ac,Frame.ad,Frame.bc,Frame.rootA,Frame.rootD,Frame.insideBC,riseB,riseC,unitOf,phase] at h root ⊢
    grind (branches := 3000) only

end Xinghan.Joint
