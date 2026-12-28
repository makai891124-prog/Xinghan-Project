import FifteenLamp
import FifteenNeighbors

/-!
24 个顶点，152 处同面接法。下行表按原图实边编号。
灯罩的旋转已经作用于实边到种子的表，几何检查另见 four_lamps.py。
-/

namespace Xinghan.Marked.Belt

def belt24 : Web where
  stars := [(1,14,3),
    (28,22,21),
    (5,7,10),
    (17,2,3),
    (4,0,8),
    (12,9,15),
    (33,27,26),
    (30,29,35),
    (8,5,12),
    (35,33,34),
    (32,28,30),
    (34,31,32),
    (15,1,4),
    (23,25,26),
    (9,11,13),
    (17,27,19),
    (20,11,10),
    (20,22,24),
    (31,25,24),
    (16,7,6),
    (0,2,6),
    (29,18,19),
    (23,14,13),
    (16,18,21)]
  faces := [[1,4,0,2,3],
    [1,14,13,9,15],
    [14,3,17,27,26,23],
    [28,30,29,18,21],
    [28,22,24,31,32],
    [22,21,16,7,10,20],
    [5,12,9,11,10],
    [5,7,6,0,8],
    [17,2,6,16,18,19],
    [4,15,12,8],
    [33,34,31,25,26],
    [33,27,19,29,35],
    [30,32,34,35],
    [23,25,24,20,11,13]]
  cups := [0,1,2,3,4,5]
  zipRows := [[0,1],[0,2],[2,3],[1,3],[1,4],[1,2,4],[2,5],[1,5]]

def north24 := [[1],[2],[3],[2,3],[5],[1],[1,3],[3],[1,5],[2],[1,3],[3],[5],[2,3],[3],[2,5],[1],[2],[0],[0,2],[1],[0,1],[0],[2],[0,1],[0],[0,2],[0],[1],[2],[1,4],[1],[4],[2],[1,4],[1,2,4]]
def turn24 := [[2],[2],[3],[2,3],[2,5],[1],[2,3],[3],[5],[1],[1,3],[3],[1,5],[1,3],[3],[5],[2],[2],[0],[0,2],[1],[0,2],[0],[1],[0,1],[0],[0,1],[0],[2],[2],[1,2,4],[1],[1,4],[1],[4],[1,4]]

def beam24_0 : Lamp := ⟨north24,[0,0,1],[0,2,3,4,5]⟩

set_option maxHeartbeats 3000000 in
theorem price24_0 : priced belt24 beam24_0 := by rfl

def beam24_1 : Lamp := ⟨north24,[0,1,1],[0,1,3,5]⟩

set_option maxHeartbeats 3000000 in
theorem price24_1 : priced belt24 beam24_1 := by rfl

def beam24_2 : Lamp := ⟨north24,[0,3,32],[0,2,5]⟩

set_option maxHeartbeats 3000000 in
theorem price24_2 : priced belt24 beam24_2 := by rfl

def beam24_3 : Lamp := ⟨turn24,[5,5,0],[0,2,3,4,5]⟩

set_option maxHeartbeats 3000000 in
theorem price24_3 : priced belt24 beam24_3 := by rfl

def beams24 := [beam24_0,beam24_1,beam24_2,beam24_3]

set_option maxHeartbeats 2000000 in
theorem shape24 : beams24.all (audit belt24) = true := by decide

set_option maxHeartbeats 2000000 in
theorem faces24 : full belt24 beams24 = true := by decide

theorem four_on_24 : coverage belt24 beams24 := by
  apply all_ports faces24 shape24
  intro l h
  simp only [beams24,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact price24_0
  · exact price24_1
  · exact price24_2
  exact price24_3

end Xinghan.Marked.Belt
