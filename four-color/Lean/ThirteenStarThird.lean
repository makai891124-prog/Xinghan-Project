import ThirteenStarSmall

/-! 如果整个角上只有两个外邻点，就必须检查它们与同一个内邻点组成的三角形。
这个三角形不需要在给定面表中出现。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


theorem Frame.two_kinds (g : u.good) (p : v.rootD) (q : w.insideBC)
    (a : u.link v) (b : u.link w) :
    u.rootA ∨ u.insideBC := by
  simp only [link,good,rootD,rootA,insideBC,root,ad,bc,roam] at *
  grind only

theorem ViewPair.fixed_rise (p : x.now.la) (q : y.now.ld) (r : z.now.lb) (s : z.mid.rootD)
    (a : x.mid.rootA ∨ x.mid.insideBC) (b : y.mid.rootA ∨ y.mid.insideBC)
    (good : x.mid.good) (fine : y.mid.good) :
    (x.rise z = 4 ∨ x.rise z = 0) ∧ (y.rise z = -2 ∨ y.rise z = 2) := by
  simp only [rise,show x.now.fixedAD from .inl p,show y.now.fixedAD from .inr q,r.1,
    riseB,s,p.1,q.2.1,q.1,p.2.1,ite_true,ite_false,unitOf]
  simp only [Frame.good,Frame.insideBC,Frame.rootA,Frame.root,Frame.ad,Frame.bc,Frame.lc] at *
  grind only

theorem ViewPair.third_edge (k : x.patch y z) (p : x.now.la) (q : y.now.ld)
    (r : z.now.lb) (s : z.mid.rootD) (l : x.six y z = 2)
    (h : w.insideBC) (a : x.mid.link z.mid) (b : x.mid.link w)
    (c : y.mid.link z.mid) (d : y.mid.link w) (g : w.good) (m : Frame.mixed x.mid y.mid w) : False := by
  have one := Frame.two_kinds k.1.2.1 s h a b
  have two := Frame.two_kinds k.2.1.2.1 s h c d
  obtain ⟨u,v⟩ := fixed_rise p q r s one two k.1.2.1 k.2.1.2.1
  rw [six_outer k (.inl p.1) (.inr q.1) (.inl r.1)] at l
  have left : x.mid.ad → x.rise z = 4 := by
    intro ha
    have f := one.resolve_right (fun t => k.1.2.1.mp ha (.inl t.1))
    simp [rise,show x.now.fixedAD from .inl p,r.1,riseB,s,f,p.1]
  have right : y.mid.ad → y.rise z = -2 := by
    intro ha
    have f := two.resolve_right (fun t => k.2.1.2.1.mp ha (.inl t.1))
    simp [rise,show y.now.fixedAD from .inr q,r.1,riseB,s,f,q.2.1]
  rcases m.1 with t|t|t
  · have := left t
    omega
  · have := right t
    omega
  exact g.mp t (.inl h.1)

end Xinghan.Joint
