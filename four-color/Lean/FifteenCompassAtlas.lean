import FifteenCompassExhibit

/-!
同一组实边和同一张端口表。逐组检查 8 个因子、24 条边的标签、固定的三个名字，以及三种放点的精确系数。无须预先给出边着色。
-/
namespace Xinghan.Marked.Compass

open Exchange Pivot Wide

def sample0 : Exhibit := ⟨
  [[2,3],[2,3],[0,3],[0,3],[0,4],[1,4],[1,5],[0,5]],
  [[0,5],[0,4],[3],[3],[1,5],[1,4],[0],[0],[0],[0],[1],[1],
   [5],[5],[4],[4],[0,3],[0,3],[3],[2,3],[2],[3],[2,3],[2]]⟩

theorem sample0_ok : Gives sample0 (false,false,false) := by
  apply direct (k := [5,4]) (t := [3])
  · unfold Prepared; decide
  · exact List.Perm.refl _
  · decide
  · decide

def sample1 : Exhibit := ⟨
  [[2,3],[2,4],[0,2,4],[0,2,3,4],[0,1,2,4],[0,2,3,4],[1,5],[0,5]],
  [[0,5],[3],[3],[3],[1,5],[0,1,2,4],[0],[0,2,3,4],[0],[0,2,3,4],[1],[1],
   [5],[5],[0,2,4],[0,2,4],[0,2,4],[0,2,4],[2,4],[2,3],[2],[2,4],[4],[2]]⟩

theorem sample1_ok : Gives sample1 (false,false,true) := by
  apply direct (k := [5,3]) (t := [4])
  · unfold Prepared; decide
  · exact List.Perm.cons 5 (List.Perm.swap 3 4 [])
  · decide
  · decide

def sample2 : Exhibit := ⟨
  [[2,3],[2],[0,3],[0],[0,4],[1,4],[1,5],[0,5]],
  [[0,5],[0,4],[3],[3],[1,5],[1,4],[0],[0],[0],[0],[1],[1],
   [5],[5],[4],[4],[0,3],[0,3],[3],[2,3],[2],[3],[2,3],[2]]⟩

theorem sample2_ok : Gives sample2 (false,true,false) := by
  apply direct (k := [5,4]) (t := [3])
  · unfold Prepared; decide
  · exact List.Perm.refl _
  · decide
  · decide

def sample3 : Exhibit := ⟨
  [[2,3],[1,3],[0,1,3],[0,1,2,3],[1,4],[4],[1,5],[0,5]],
  [[0,5],[1,4],[3],[3],[1,5],[1,4],[0],[1],[0],[1],[1],[1],
   [5],[5],[4],[4],[1,3],[1,3],[0,1,3],[2,3],[2],[0,1,3],[0,1,2,3],[2]]⟩

theorem sample3_ok : Gives sample3 (false,true,true) := by
  apply direct (k := [5,4]) (t := [3])
  · unfold Prepared; decide
  · exact List.Perm.refl _
  · decide
  · decide

def sample4 : Exhibit := ⟨
  [[2,3],[2,3,4],[0,3],[0,4],[0],[0,1,4],[1,5],[0,5]],
  [[0,5],[4],[4],[3],[1,5],[0,1,4],[0],[0],[0],[0],[1],[1],
   [5],[5],[0,4],[0,4],[0,4],[0,3],[4],[2,3],[2,3,4],[3],[2,3],[2]]⟩

theorem sample4_ok : Gives sample4 (true,false,false) := by
  apply direct (k := [5,4]) (t := [3])
  · unfold Prepared; decide
  · exact List.Perm.refl _
  · decide
  · decide

def sample5 : Exhibit := ⟨
  [[0,2],[2,3],[3,4],[0,3,4],[3],[1,3,4],[1,5],[0,5]],
  [[0,5],[4],[4],[2,3],[1,5],[1,3,4],[0],[3],[0],[3],[1],[1],
   [5],[5],[3,4],[3,4],[3,4],[2],[0,3,4],[3],[3,4],[0,2],[0],[2]]⟩

theorem sample5_ok : Gives sample5 (true,false,true) := by
  apply direct (k := [5,4]) (t := [3])
  · unfold Prepared; decide
  · exact List.Perm.refl _
  · decide
  · decide

def sample6 : Exhibit := ⟨
  [[2,3],[2,3,4],[0,3],[0,4],[0,1,3],[0],[1,5],[0,5]],
  [[0,5],[3],[4],[3],[1,5],[0,1,3],[0],[0],[0],[0],[1],[1],
   [5],[5],[0,3],[0,3],[0,4],[0,3],[4],[2,3],[2,3,4],[3],[2,3],[2]]⟩

theorem sample6_ok : Gives sample6 (true,true,false) := by
  apply direct (k := [5,4]) (t := [3])
  · unfold Prepared; decide
  · exact List.Perm.refl _
  · decide
  · decide

def sample7 : Exhibit := ⟨
  [[1,2],[0,2],[1,3],[0,1,3],[1,4],[4],[1,5],[0,5]],
  [[0,5],[1,4],[3],[1,2],[1,5],[1,4],[0],[1],[0],[1],[1],[1],
   [5],[5],[4],[4],[1,3],[2],[0,1,3],[1],[1,3],[0,2],[0],[2]]⟩

theorem sample7_ok : Gives sample7 (true,true,true) := by
  apply direct (k := [5,4]) (t := [3])
  · unfold Prepared; decide
  · exact List.Perm.refl _
  · decide
  · decide

end Xinghan.Marked.Compass
