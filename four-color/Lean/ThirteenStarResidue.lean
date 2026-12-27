import ThirteenStarFans

/-! 外邻点的一个余数指定正反两个时间方向上的读数。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


variable {a b c : ViewPair}

theorem Frame.by_root (j : u.good) (p : v.rootD) (h : u.link v) :
    u.rootA ∨ u.lb ∨ u.lc ∨ u.insideBC := by
  simp only [good,rootD,link,rootA,root,ad,bc,roam,lb,lc,insideBC] at *
  grind only

theorem ViewPair.rise_a (s : x.now.la) (r : y.now.lb) (d : y.mid.rootD)
    (g : x.mid.good) (h : x.mid.link y.mid) :
    (x.rise y = 4 ∧ x.mid.rootA) ∨ (x.rise y = 2 ∧ x.mid.lc) ∨ x.rise y = 0 := by
  have v := Frame.by_root g d h
  simp only [rise,show x.now.fixedAD from .inl s,r.1,riseB,d,s.1,s.2.1,
    ite_true,unitOf]
  simp only [Frame.lb,Frame.lc,Frame.insideBC,Frame.rootA,Frame.root,Frame.good,Frame.ad,Frame.bc]
    at g v ⊢
  grind only

theorem ViewPair.rise_d (s : x.now.ld) (r : y.now.lb) (d : y.mid.rootD)
    (g : x.mid.good) (h : x.mid.link y.mid) :
    (x.rise y = -2 ∧ x.mid.rootA) ∨ (x.rise y = 0 ∧ x.mid.lb) ∨ x.rise y = 2 := by
  have v := Frame.by_root g d h
  simp only [rise,show x.now.fixedAD from .inr s,r.1,riseB,d,s.1,s.2.1,ite_false,
    ite_true,unitOf]
  simp only [Frame.lb,Frame.lc,Frame.insideBC,Frame.rootA,Frame.root,Frame.good,Frame.ad,Frame.bc]
    at g v ⊢
  grind only

theorem ViewPair.rise_outer (s : x.aligned y z a b c) (p : x.now.lb)
    (m : y.now.ad) (n : z.now.ad) :
    (z.rise x - y.rise x - 2) % 6 = 0 := by
  have h := (aligned_full s p n).1
  rw [six_rotate,six_outer (aligned_rot s).2.1 m n (.inl p.1)] at h
  omega

theorem ViewPair.rise_cyan (s : x.aligned y z a b c) (p : x.now.lb)
    (m : y.now.la) (q : z.now.bc) (g : y.rise x = 4) : z.mid.lc := by
  have outer := Frame.ex_ad s.1.2.1
  have cyan := other_cyan (patch_rotate (patch_turn s.2.1)) p q
  have act := aligned_rot (aligned_rot (aligned_flip s))
  have e := (aligned_full act (Frame.ex_cyan s.1.2.2 cyan) (outer.mp (.inl m.1))).2.1
  rw [← six_rotate y,six_inner (aligned_rot s).2.1 (.inl m.1) q (.inl p.1),g] at e
  simp only [rise,show y.now.fixedAD from .inl m,cyan.2,cyan.1,ite_false,ite_true,riseC] at e
  grind only

theorem ViewPair.rise_blue (s : x.aligned y z a b c) (p : x.now.lb)
    (q : y.now.bc) (m : z.now.ld) (g : z.rise x = -2) : y.mid.lb := by
  have cyan := other_cyan s.2.1 p q
  have e := (aligned_full s p (.inr m.1)).1
  rw [← six_rotate z,six_inner (aligned_rot (aligned_rot s)).2.1 (.inr m.1) (.inl p.1) q,g] at e
  simp only [rise,show z.now.fixedAD from .inr m,cyan.2,cyan.1,ite_false,ite_true,riseC] at e
  grind only

end Xinghan.Joint
