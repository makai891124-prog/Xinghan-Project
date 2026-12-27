import ThirteenSixOuter

/-! 一个外点，两个内点。取向由内边读作 B 到 C 还是 C 到 B 决定。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


set_option maxHeartbeats 4000000 in
theorem ViewPair.six_bc (h : x.patch y z)
    (a : x.now.fixedAD) (b : y.now.lb) (c : z.now.lc) :
    0 ≤ x.six y z ∧ x.six y z ≤ 2 ∧ (x.six y z = 2 → y.mid.rootD) := by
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
    Frame.ac,Frame.ad,Frame.bc,Frame.rootA,Frame.rootD,Frame.insideBC,riseB,riseC,unitOf] at h ⊢
    grind (branches := 3000) only

end Xinghan.Joint
