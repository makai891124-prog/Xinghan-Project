import ThirteenStarComplete

/-! 若同一个点在另一批仍是自由 BC 点，沿它的外邻链，中间的根 A 状态交替。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


set_option maxHeartbeats 2800000 in
theorem ViewPair.root_alternates (h : x.patch y z) (a : x.now.la) (d : y.now.ld) (b : z.now.lc)
    (free : z.mid.insideBC) :
    x.mid.rootA ↔ ¬ y.mid.rootA := by
  have p := Frame.la_at a h.1.1
  have q := Frame.ld_at d h.2.1.1
  have r := Frame.lc_at b h.2.2.1.1
  rw [propext (iff_false_intro h.2.2.1.2.2.1)] at r
  cases x; cases y; cases z
  simp only at p q r
  subst_vars
  clear a d b
  simp [patch,outside,route,traverse,leg,reverseBC,swap,witness,Frame.link,Frame.mixed,Frame.good,Frame.disjoint,
    Frame.exclude,Frame.prevNonC,
    Frame.prevBC,Frame.prevAD,Frame.nonD,Frame.prevA,Frame.prevC,Frame.root,Frame.roam,Frame.bd,
    Frame.ac,Frame.ad,Frame.bc,Frame.rootA,Frame.insideBC] at h free ⊢
  grind (branches := 2400) only

theorem ViewPair.root_near (p : x.patch y z) (a : x.now.fixedAD) (b : y.now.ad)
    (m : z.now.lc) (n : z.mid.insideBC) : x.mid.rootA ↔ ¬ y.mid.rootA := by
  have ay : x.now.ad := a.elim (fun k => .inl k.1) (fun k => .inr k.1)
  have e := p.2.2.2.1.1.1 ay b
  have k := p.2.1.2.2.1
  rcases a with u|v
  · exact root_alternates p u ⟨e.1.mp u.1,mt e.2.mpr u.2.1,k⟩ m n
  have r := root_alternates (patch_turn p) ⟨e.2.mp v.1,mt e.1.mpr v.2.1,k⟩ v m n
  grind only

theorem ViewPair.same_free_rise (a : x.now.la) (d : y.now.ld)
    (m : z.now.lc) (n : z.mid.insideBC) (r : x.mid.rootA ↔ ¬ y.mid.rootA) :
    x.rise z = y.rise z := by
  have t := n.1
  have k := n.2.1
  have g : ¬ z.mid.lb := fun l => l.2 k
  have h : ¬ z.mid.lc := fun l => l.2 t
  simp only [rise,show x.now.fixedAD from .inl a,show y.now.fixedAD from .inr d,
    m.1,m.2,ite_false,ite_true,riseC,n,g,h,a.1,d.2.1]
  grind only

end Xinghan.Joint
