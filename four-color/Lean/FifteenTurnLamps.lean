import FifteenTurnFrame

/-!
三张明确的轮表。六轮时允许换向，十二轮只许正旋转。全轮表使用所有二十四个正旋转。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

def halfTurn : List Frame := [
    ⟨.z,false,true,false,false⟩,
    ⟨.z,false,true,true,true⟩,
    ⟨.z,false,false,false,true⟩,
    ⟨.z,false,false,true,false⟩,
    ⟨.b,false,true,false,false⟩,
    ⟨.b,false,true,true,true⟩,
    ⟨.b,false,false,false,true⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.a,false,true,false,false⟩,
    ⟨.a,false,true,true,true⟩,
    ⟨.a,false,false,false,true⟩,
    ⟨.a,false,false,true,false⟩]

def mirrorSix : List Frame := [
    ⟨.z,true,false,true,true⟩,
    ⟨.b,true,true,false,true⟩,
    ⟨.a,true,true,true,false⟩,
    ⟨.z,true,true,false,false⟩,
    ⟨.b,true,false,true,false⟩,
    ⟨.a,true,false,false,true⟩]

def shadeLine (L : Cycle) : Bool :=
  (List.range 31).all fun i => decide (
    8*span L≤6*due L i ∧ 6*due L i≤14*span L ∧
    (oneDiff i=1 → 11*span L≤6*due L i))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4600000 in
theorem products : shadeLine (canvas mirrorSix)=true ∧ shadeLine (canvas halfTurn)=true ∧
    shadeLine (canvas ring)=true := by decide +kernel

theorem quality {f : List Frame} (z : bill (canvas f)=143*span (canvas f))
    (u : shadeLine (canvas f)=true) : Safe (canvas f) :=
  band_safe ⟨z,fun i a => of_decide_eq_true (List.all_eq_true.mp u i (List.mem_range.mpr a))⟩

theorem twelve_ok : halfTurn.length=12 ∧ ∀ t∈halfTurn,upright t=true := by
  rw [show (∀ t∈halfTurn,upright t=true) ↔ halfTurn.all upright=true from List.all_eq_true.symm]
  decide +kernel

end Xinghan.Marked.Listen.Hear.Census.Turn
