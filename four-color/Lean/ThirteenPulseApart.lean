import ThirteenPulseMissing

/-! 如果相邻两点都接触同一中心，其中至多一个中时为根 A。 -/

namespace Xinghan.Joint

open Classical
variable {x y z : ViewPair} {m n : Frame}

theorem Frame.apart_a (l : m.link n) (r : m.rootA) : ¬n.rootA := by
  simp only [rootA,root,link,ad] at *
  grind only

theorem ViewPair.off_a (h : x.patch y z) (k : z.contact)
    (p : x.mid.rootA) : y.mid.bc := by
  apply Classical.byContradiction
  intro no
  have ad := h.2.1.2.1.mpr no
  have f : x.mid.link y.mid := h.2.2.2.2.1.1
  exact Frame.apart_a f p (Frame.next_root h.2.2.2.2.1.2.1 k.2 ad)

theorem ViewPair.at_dc (h : x.patch y z) (k : z.contact)
    (p : x.atAA) (d : ¬y.now.lc) (g : ¬y.atDB) : y.now.ld ∧ y.mid.c := by
  have l := ((edges_at h k).1 p.1).resolve_right d
  exact ⟨l,Classical.byContradiction fun n =>
    g ⟨l,(off_a h k p.2).resolve_right n,n⟩⟩

theorem ViewPair.at_ab (h : x.patch y z) (k : z.contact)
    (p : x.atDA) (d : ¬y.now.lc) (g : ¬y.atAC) : y.now.la ∧ y.mid.b := by
  have l := ((edges_at h k).2.1 p.1).resolve_right d
  exact ⟨l,Classical.byContradiction fun n =>
    g ⟨l,(off_a h k p.2).resolve_left n,n⟩⟩

end Xinghan.Joint
