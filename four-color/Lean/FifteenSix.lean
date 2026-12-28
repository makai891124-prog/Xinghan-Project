import FifteenAtlas
import FifteenDodeca

/-!
同一张十二面体，六个旋转标定。每次都在自己坐标里的 D 圆盘留下两点。
地址不同就能选出一个旋转，使任何一对预先指定的不同边的新因子读一。
六个置换从原图边号映到标准图边号，方向见 marked/six.py。
-/

namespace Xinghan.Marked
open Disk

def twoOnD : Disk → Nat
  | D => 2
  | _ => 0

def sixMaps : List (List Nat) :=
  [[28,18,7,17,25,23,13,2,12,20,10,26,8,6,27,15,21,3,1,22,9,16,19,5,29,4,11,14,0,24],
   [1,12,22,24,16,6,17,27,29,11,0,2,20,14,26,5,7,25,19,21,10,3,28,4,18,15,8,23,9,13],
   [16,6,17,27,29,11,1,12,22,24,26,5,7,25,19,21,0,2,20,14,18,15,8,23,9,13,10,3,28,4],
   [0,9,8,7,6,5,4,3,2,1,11,10,19,18,17,16,15,14,13,12,29,28,27,26,25,24,23,22,21,20],
   [15,25,27,19,9,10,20,22,14,4,5,23,17,29,8,0,28,12,24,3,6,21,7,11,18,1,26,2,16,13],
   [26,16,5,15,23,21,11,0,10,28,18,24,6,4,25,13,29,1,9,20,7,14,17,3,27,2,19,12,8,22]]

def saveEdge (r : List Nat) (i : Nat) := r[i]?.getD 30

def sixLabel (r : List Nat) (e : Nat) := dodecaLabel (saveEdge r e)

def orientedMap (r : List Nat) :=
  decide (r.length = 30) && decide r.Nodup && r.all (· < 30) &&
  dodecaNet.all (fun t =>
    let g := saveEdge r
    let z := (g t.1,g t.2.1,g t.2.2)
    decide (z ∈ dodecaNet ∨ (z.2.1,z.2.2,z.1) ∈ dodecaNet ∨ (z.2.2,z.1,z.2.1) ∈ dodecaNet))

def sixBit (r : List Nat) :=
  pulseMask fourCups fiveRows twoOnD (sixLabel r)

def sixCode := address sixMaps sixBit

theorem base_prepaid : LiveFilm fourCups fiveRows (raiseAt A twoOnD) := by
  refine ⟨by decide,dodeca_valid,rfl,?_⟩
  rfl

theorem thirty_ports : (List.range 30).all (fun i => decide (i ∈ edges dodecaNet)) = true := by decide

theorem small_disk_list (l : List Disk) : ∀ i ∈ l, i ∈ fourCups := by
  intro i _
  cases i <;> decide

set_option maxHeartbeats 4000000 in
theorem six_calibrations : sixMaps.all (fun r => orientedMap r && fits dodecaNet (sixLabel r) fiveRows) = true := by
  decide

set_option maxHeartbeats 5000000 in
theorem thirty_distinct : ((List.range 30).map sixCode).Nodup := by decide

set_option maxHeartbeats 5000000 in
theorem six_sizes : sixMaps.all (fun r => decide (((List.range 30).filter (sixBit r)).length = 14)) = true := by
  decide

set_option maxHeartbeats 5000000 in
theorem six_not_dark : (List.range 30).all (fun i => (sixCode i).any id) = true := by decide

theorem any_two_edges (i j : Nat) (a : i < 30) (b : j < 30) (n : i ≠ j) :
    ∃ r ∈ sixMaps, orientedMap r = true ∧ fits dodecaNet (sixLabel r) fiveRows = true ∧
      portResult fourCups fiveRows twoOnD dodecaNet (sixLabel r) i j := by
  have d := code_distinct thirty_distinct a b n
  obtain ⟨r,m,g⟩ := different_lamp d
  have k := List.all_eq_true.mp six_calibrations r m
  rw [Bool.and_eq_true] at k
  have u : i ∈ edges dodecaNet := of_decide_eq_true (List.all_eq_true.mp thirty_ports i (List.mem_range.mpr a))
  have v : j ∈ edges dodecaNet := of_decide_eq_true (List.all_eq_true.mp thirty_ports j (List.mem_range.mpr b))
  exact ⟨r,m,k.1,k.2,bright_port k.2 u v (small_disk_list _) (small_disk_list _)
    (by decide) base_prepaid g⟩

end Xinghan.Marked
