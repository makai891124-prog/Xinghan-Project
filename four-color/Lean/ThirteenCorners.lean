import ThirteenPassage

/-! 包含关系决定靠近 r 的标记端点上哪些列仍可变。 -/

namespace Xinghan.Joint
open Classical

theorem Window.front_ra {u : Window} (k : u.ra) (g : u.overlap) (m : u.wideOut) :
    u = ⟨u.ad,True,True,¬u.ad ∨ u.high,u.ad ∨ u.backL,¬u.ad ∧ u.backH⟩ := by
  apply expand
  simp only [ra,overlap,wideOut,opened] at *
  grind only

theorem Window.front_rd {u : Window} (k : u.rd) (g : u.overlap) (m : u.wideOut) :
    u = ⟨u.ad,u.ad,¬u.ad ∨ u.low,True,¬u.ad ∧ u.backL,u.ad ∨ u.backH⟩ := by
  apply expand
  simp only [rd,overlap,wideOut,opened] at *
  grind only

theorem Window.back_ra {u : Window} (k : u.ra) (g : u.overlap) (m : u.wideIn) :
    u = ⟨u.ad,True,u.ad ∨ u.low,¬u.ad ∧ u.high,True,¬u.ad ∨ u.backH⟩ := by
  apply expand
  simp only [ra,overlap,wideIn,opened] at *
  grind only

theorem Window.back_rd {u : Window} (k : u.rd) (g : u.overlap) (m : u.wideIn) :
    u = ⟨u.ad,u.ad,¬u.ad ∧ u.low,u.ad ∨ u.high,¬u.ad ∨ u.backL,True⟩ := by
  apply expand
  simp only [rd,overlap,wideIn,opened] at *
  grind only

end Xinghan.Joint
