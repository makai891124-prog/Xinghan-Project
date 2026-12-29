import FifteenTurnTwoGoals

/-!
把同一套低价路线绕遍所有角度仍读不出的两张四人表。换另一种问序，第三问就能分开。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def fan (s : Frame) : Path :=
  let p := s.pivot
  let q := Faces.turn p
  let r := Faces.turn q
  let u := s.u
  let v := s.v
  let w := s.w
  if s.reverse then
    [⟨q,v,u⟩,⟨q,!v,u⟩,⟨q,v,!u⟩,⟨r,u,w⟩,⟨r,u,!w⟩]
  else
    [⟨r,u,v⟩,⟨r,u,!v⟩,⟨r,!u,v⟩,⟨q,w,u⟩,⟨q,!w,u⟩]

def leftFour : Crowd := fun j => if j∈[10,11,17,20] then 1 else 0
def rightFour : Crowd := fun j => if j∈[9,12,18,19] then 1 else 0
def anonymous (X : Crowd) (l : Path) := (List.range 6).map fun n => left X (l.take n)

theorem concrete : fan ⟨.a,true,false,false,false⟩=[rim 0,rim 4,rim 8,rim 1,rim 3] ∧
    chart pivot=[rim 5,rim 6,rim 1,rim 11,rim 0] := ⟨rfl,rfl⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem fan_rows :
    acrossAll (fun s => decide (anonymous leftFour (fan s)=anonymous rightFour (fan s)))=true :=
  by decide +kernel

theorem invisible (s : Frame) (n : Nat) :
    left leftFour ((fan s).take n)=left rightFour ((fan s).take n) := by
  have h : anonymous leftFour (fan s)=anonymous rightFour (fan s) :=
    of_decide_eq_true (List.all_eq_true.mp fan_rows _ (included s))
  have r (i : Nat) (a : i<6) :
      left leftFour ((fan s).take i)=left rightFour ((fan s).take i) :=
    line (s:=List.range 6) (f:=fun i => left leftFour ((fan s).take i))
      (g:=fun i => left rightFour ((fan s).take i)) h i (List.mem_range.mpr a)
  by_cases a : n<6
  · exact r _ a
  have t := r 5 (by decide)
  have u : (fan s).length=5 := by simp only [fan];split <;> rfl
  rw [List.take_of_length_le (by omega : (fan s).length≤5)] at t
  rwa [List.take_of_length_le (by omega : (fan s).length≤n)]

theorem lost (f : List Frame) :
    ¬Reads 0 (f.map fan) ∧
    left leftFour ((chart ⟨.b,true,true,false,true⟩).take 3)=1 ∧
    left rightFour ((chart ⟨.b,true,true,false,true⟩).take 3)=0 := by
  refine ⟨?_,rfl,rfl⟩
  intro t
  have r : Agree 0 (f.map fan) leftFour rightFour := by
    refine ⟨rfl,?_⟩
    intro l a n
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp a
    simp only [Nat.mod_zero,invisible]
  have h := t _ _ r 10 (by decide)
  contradiction

end Xinghan.Marked.Listen.Hear.Census.Turn
