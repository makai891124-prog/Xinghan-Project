import ThirteenStitchArrow

/-! 在没有同时翻动指定点的面上，有向边的标记必在同一端延续。 -/

namespace Xinghan.Joint.Stitch

open Xinghan.Joint.Fourteen (gap off)

open Xinghan.Joint.Offset (Tape sparse root edge)


open Xinghan.Joint.Offset (clear separated)

set_option maxHeartbeats 7000000 in
theorem follow {x y z : Tape} (c : face x y z) (s : safe x y z) (h : arrow x y) :
    arrow x z ↔ ¬arrow z y := by
  obtain ⟨a,b,d,e,f,g⟩ := c
  rw [arrow] at h
  rcases h with h|h|h|h <;>
    simp only [safe,skip,scene,away,apart,regular,sparse,root,edge,clear,separated,gap,arrow,
      u₁,v₁,u₂,v₂,u₃,v₃,u₄,v₄,near,far,first,later,off] at *
  all_goals grind (branches := 8000) only

end Xinghan.Joint.Stitch
