import FifteenLamp
import FifteenNeighbors

/-!
16 个顶点，92 处同面接法。下行表按原图实边编号。
灯罩的旋转已经作用于实边到种子的表，几何检查另见 four_lamps.py。
-/

namespace Xinghan.Marked.Belt

def belt16 : Web where
  stars := [(8,5,12),
    (12,9,15),
    (17,2,3),
    (23,21,22),
    (9,11,13),
    (19,11,10),
    (21,14,13),
    (4,0,8),
    (5,7,10),
    (16,7,6),
    (20,16,18),
    (22,19,20),
    (15,1,4),
    (0,2,6),
    (1,14,3),
    (18,17,23)]
  faces := [[8,4,15,12],
    [8,5,7,6,0],
    [5,12,9,11,10],
    [9,15,1,14,13],
    [17,23,21,14,3],
    [17,2,6,16,18],
    [2,3,1,4,0],
    [23,18,20,22],
    [21,22,19,11,13],
    [19,20,16,7,10]]
  cups := [0,1,2,3,4]
  zipRows := [[0,1],[0,2],[0,2,3],[0,1,2,3],[0,1,4],[0,1,3,4]]

def north16 := [[0,1],[0,1],[1],[0],[4],[3],[0],[0,2],[0,1,4],[3],[0,2,3],[0,2],[0,1,3,4],[0,2,3],[1],[0,1,4],[2],[0,1],[0],[3],[0,2],[0,1,2,3],[0,2,3],[1]]
def turn16 := [[3],[0,1],[0,2],[0],[0,1,4],[3],[0,2,3],[0,2],[0,1,3,4],[0,1],[0,2,3],[1],[0,1,4],[0],[1],[4],[3],[2],[0,2],[0,1,2,3],[0,2,3],[0,1],[1],[0]]

def beam16_0 : Lamp := ⟨north16,[0,0,7],[0,1,3,4]⟩

set_option maxHeartbeats 3000000 in
theorem price16_0 : priced belt16 beam16_0 := by rfl

def beam16_1 : Lamp := ⟨north16,[0,2,7],[1,3,4]⟩

set_option maxHeartbeats 3000000 in
theorem price16_1 : priced belt16 beam16_1 := by rfl

def beam16_2 : Lamp := ⟨turn16,[1,1,2],[0,1,3,4]⟩

set_option maxHeartbeats 3000000 in
theorem price16_2 : priced belt16 beam16_2 := by rfl

def beam16_3 : Lamp := ⟨turn16,[1,14,19],[1]⟩

set_option maxHeartbeats 3000000 in
theorem price16_3 : priced belt16 beam16_3 := by rfl

def beams16 := [beam16_0,beam16_1,beam16_2,beam16_3]

set_option maxHeartbeats 2000000 in
theorem shape16 : beams16.all (audit belt16) = true := by decide

set_option maxHeartbeats 2000000 in
theorem faces16 : full belt16 beams16 = true := by decide

theorem four_on_16 : coverage belt16 beams16 := by
  apply all_ports faces16 shape16
  intro l h
  simp only [beams16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact price16_0
  · exact price16_1
  · exact price16_2
  exact price16_3

end Xinghan.Marked.Belt
