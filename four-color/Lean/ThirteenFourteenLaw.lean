import ThirteenFourteenArrow

/-! 在三个相邻点的同一份读数上，若第一条边有标记，则另两条中恰好一条在同端也有标记。 -/

namespace Xinghan.Joint.Fourteen


variable {x y z : Read}

set_option maxHeartbeats 1200000 in
theorem follow (c : corner x y z) (h : arrow x y) : arrow x z ↔ ¬ arrow z y := by
  obtain ⟨a,b,d,e,f,g,i⟩ := c
  simp only [Read.ok, gap, beside, disjoint, clear, limits, arrow, Read.west,
    Read.east, Read.north, Read.south, Read.a, Read.h, Read.k, off] at *
  grind only

end Xinghan.Joint.Fourteen
