import FifteenExchangeScan

/-!
同一张网的四条实边 13、14、16、17 分别记成 A、B、C、D。其他三张盘留空。
-/
namespace Xinghan.Marked.Exchange.Sixteen

open Q Pivot Wide

def web : List (Star Nat) := [
  (0,6,13),(1,7,15),(18,8,16),(3,9,17),(4,10,12),(5,11,14),
  (0,12,8),(4,13,11),(1,14,9),(5,15,10),(2,16,7),(21,17,6),
  (20,22,18),(20,2,19),(23,21,22),(23,19,3)]

def panel : List Nat := [0,1,2,3]
def zero : List Nat := [6,5,4]

def left : List (List Nat) := [
  [3,4],[1,4],[1,4,5],[2,5],[0,4],[0,4,5],[2,5,6],[3,4,6]]
def right : List (List Nat) := [
  [3,4],[2,4],[1,4],[1,5],[0,5],[0,4],[2,4,6],[3,4,6]]

def tagsL : List (List Nat) := [
  [0,4],[1,4],[2,5],[3,4],[0,4],[1,4],[4],[5],[5],[4],[5],[4],
  [0,4,5],[0],[1],[1,4,5],[2],[3],[2,5],[6],[2,5,6],[3,4],[6],[3,4,6]]
def tagsR : List (List Nat) := [
  [0,4],[1,4],[2,4],[3,4],[0,5],[1,5],[4],[4],[4],[4],[5],[5],
  [0],[0],[1],[1],[2],[3],[2,4],[6],[2,4,6],[3,4],[6],[3,4,6]]

def labL (e : Nat) := tagsL[e]?.getD []
def labR (e : Nat) := tagsR[e]?.getD []
def ports : List Nat := [13,14,16,17]

def path : List (Move Nat) := zero.map .small

theorem frame :
    fits web labL left = true ∧ fits web labR right = true ∧
    ports.map labL = panel.map (fun i => [i]) ∧
    ports.map labR = panel.map (fun i => [i]) := by decide

def le (i j : Nat) := decide (i ≤ j)

theorem left_exact : Exact zero panel left [[3,1,0],[1,2,0]] := by
  exact contract_exact (le := le) (ms := path) (by decide)

theorem left_two : TwoRows panel (light zero panel left) :=
  two_of_exact left_exact rfl

def movieL := light zero panel left
def movieR := light zero panel right

end Xinghan.Marked.Exchange.Sixteen
