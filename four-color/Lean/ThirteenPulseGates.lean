import ThirteenPulseCurl

/-! 中心两侧的相邻颜色。普通情形只需排除 C 到根 A 的一类邻点。 -/

namespace Xinghan.Joint

open Classical
variable {x y z : ViewPair} {m n : Frame}

open Pulse

theorem Frame.next_root (l : m.link n) (h : n.rootD) :
    m.ad → m.rootA := by
  simp only [link,rootD,rootA,root,roam,ad] at *
  grind only

theorem ViewPair.edges_at (h : x.patch y z) (k : z.contact) :
    (x.now.la → y.now.ld ∨ y.now.lc) ∧ (x.now.ld → y.now.la ∨ y.now.lc) ∧
    (x.mid.lc → y.mid.lb ∨ y.mid.rootA) ∧ (x.mid.lb → y.mid.lc ∨ y.mid.rootA) := by
  have f : y.mid.ad → y.mid.rootA :=
    Frame.next_root h.2.2.2.2.1.2.1 k.2
  have g := h.2.2.2.1.1
  have t := h.2.2.2.1.2.1
  have m : x.mid.link y.mid := h.2.2.2.2.1.1
  have o := h.2.1
  have n := h.2.2.1
  simp only [contact,outside,Frame.good,Frame.link,Frame.la,Frame.lb,Frame.lc,Frame.ld,
    Frame.ad,Frame.bc] at f g t m o n k ⊢
  grind only

theorem ViewPair.gates_at (h : x.patch y z) (k : z.contact) (p : ¬y.atCA) :
    (x.atAC → oneOf y.atDB y.atDA y.atCB) ∧
    (x.atDB → oneOf y.atAC y.atAA y.atCC) := by
  have f := edges_at h k
  have o := h.2.1
  simp only [atAC,atDB,atDA,atAA,atCC,atCB,atCA,oneOf,outside,Frame.good,Frame.la,Frame.ld,
    Frame.lb,Frame.lc,Frame.rootA,Frame.ad,Frame.bc] at f o p ⊢
  grind only

end Xinghan.Joint
