import FifteenTurnFrame

/-!
核对坐标架上的点表。每张双路卷只在一个轴上出现相对面异号。挑出指定的三张，数其中第五问才亮的张数。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
theorem basics :
    (canvas allFrames).all (fun l => decide (compute l=143))=true := by decide +kernel

theorem cost_frame (s : Frame) : price (chart s)=143 := by
  rw [units_sum]
  exact of_decide_eq_true (List.all_eq_true.mp basics _ (List.mem_map.mpr ⟨s,included s,rfl⟩))

theorem tariff (f : List Frame) : bill (canvas f)=143*span (canvas f) := by
  induction f with
  | nil => rfl
  | cons s f ih =>
    change bill (chart s::canvas f)=143*span (chart s::canvas f)
    rw [new_bill,cost_frame,ih,show span (chart s::canvas f)=span (canvas f)+1 by simp [span]]
    omega

def whole (l : Path) := steps l 0+steps l 3+steps l 15
def late (l : Path) (i : Nat) : Int := if steps l i=5 then 1 else 0
def signCount (l : Path) := whole l+late l 6+late l 27+late l 13

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem readings : acrossAll (fun s => decide (
    singles (steps (chart s))=14 ∧ chains (steps (chart s))=11 ∧
    chains (late (chart s))=1 ∧
    signCount (chart s)%2=(if upright s then 0 else 1)))=true := by decide +kernel

theorem account (s : Frame) : singles (steps (chart s))=14 ∧ chains (steps (chart s))=11 ∧
    chains (late (chart s))=1 ∧ signCount (chart s)%2=(if upright s then 0 else 1) :=
  of_decide_eq_true (List.all_eq_true.mp readings s (included s))

end Xinghan.Marked.Listen.Hear.Census.Turn
