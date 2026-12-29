import FifteenTurnRace

/-!
立方体上标定一个有向正交坐标架。固定中心轴后，另两轴可以按正序或逆序。三根轴各选一个正向。upright 对应基准问序的纯旋转。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

structure Frame where
  pivot : P
  reverse : Bool
  u : Bool
  v : Bool
  w : Bool
  deriving Repr, DecidableEq

def upright (s : Frame) := s.reverse ^^ s.u ^^ s.v ^^ s.w

def chart (s : Frame) : Path :=
  let p := s.pivot
  let q := Faces.turn p
  let r := Faces.turn q
  let u := s.u
  let v := s.v
  let w := s.w
  if s.reverse then
    [⟨q,v,u⟩,⟨q,!v,u⟩,⟨r,!u,w⟩,⟨r,!u,!w⟩,⟨p,w,v⟩]
  else
    [⟨r,u,v⟩,⟨r,u,!v⟩,⟨q,w,!u⟩,⟨q,!w,!u⟩,⟨p,v,w⟩]

def canvas (s : List Frame) : Cycle := s.map chart

def ring : List Frame := [
    ⟨.z,false,true,false,false⟩,
    ⟨.z,false,true,true,true⟩,
    ⟨.z,false,false,false,true⟩,
    ⟨.z,false,false,true,false⟩,
    ⟨.z,true,true,false,true⟩,
    ⟨.z,true,true,true,false⟩,
    ⟨.z,true,false,false,false⟩,
    ⟨.z,true,false,true,true⟩,
    ⟨.b,true,true,false,true⟩,
    ⟨.b,true,true,true,false⟩,
    ⟨.b,true,false,false,false⟩,
    ⟨.b,true,false,true,true⟩,
    ⟨.b,false,true,false,false⟩,
    ⟨.b,false,true,true,true⟩,
    ⟨.b,false,false,false,true⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.a,false,true,false,false⟩,
    ⟨.a,false,true,true,true⟩,
    ⟨.a,false,false,false,true⟩,
    ⟨.a,false,false,true,false⟩,
    ⟨.a,true,true,false,true⟩,
    ⟨.a,true,true,true,false⟩,
    ⟨.a,true,false,false,false⟩,
    ⟨.a,true,false,true,true⟩]

def allFrames : List Frame := ring++ring.map (fun s => {s with w := !s.w})

def acrossAll (p : Frame → Bool) := allFrames.all p

theorem size_ring : ring.length=24 := rfl

theorem included (s : Frame) : s∈allFrames := by
  obtain ⟨p,t,u,v,w⟩ := s
  cases p <;> cases t <;> cases u <;> cases v <;> cases w <;> decide +kernel

theorem actual_turn (s : Frame) : upright s=true ↔ s∈ring := by
  obtain ⟨p,t,u,v,w⟩ := s
  cases p <;> cases t <;> cases u <;> cases v <;> cases w <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6500000 in
theorem complete_frames : Real (canvas allFrames) := real_check (by decide +kernel)

theorem real_frame (s : Frame) : Good (chart s) :=
  valid complete_frames _ (List.mem_map.mpr ⟨s,included s,rfl⟩)

theorem valid_chart (f : List Frame) : Valid (canvas f) := by
  intro p h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  exact real_frame s

end Xinghan.Marked.Listen.Hear.Census.Turn
