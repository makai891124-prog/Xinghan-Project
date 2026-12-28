import ThirteenOffsetArrow

/-! 同一张面三点的匹配延续。第三点不预先指定。 -/

namespace Xinghan.Joint.Offset

open Xinghan.Joint.Fourteen (gap off)


set_option maxHeartbeats 5600000 in
theorem follow {x y z : Tape} (c : face x y z) (h : arrow x y) :
    arrow x z ↔ ¬arrow z y := by
  obtain ⟨a,b,d,e,f,g⟩ := c
  rw [arrow] at h
  rcases h with h|h|h|h <;>
    simp only [regular, sparse, intact, root, edge, clear, separated, gap, arrow,
    u₁,v₁,u₂,v₂,u₃,v₃,u₄,v₄,off] at *
  all_goals grind (branches := 7000) only

end Xinghan.Joint.Offset
