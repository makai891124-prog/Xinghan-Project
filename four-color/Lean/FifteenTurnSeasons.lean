import FifteenTurnEighteen

/-!
可先加任意多个二十四轮循环。下标 n 是允许的更换次数。开关 true 表示只用正旋转，false 也允许镜像。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}

def extend : Nat → List Frame → List Frame
  | 0,g => g
  | n+1,g => cycle24++extend n g

def count (b : Bool) (n : Nat) :=
  if b=true ∧ n=1 then 24 else 6*((8*(n+1)+6)/6)

def schedule (b : Bool) (n : Nat) :=
  if n%3=0 then extend (n/3) baseOne
  else if n%3=2 then extend (n/3) baseThree
  else if b=true then
    if n=1 then cycle24 else extend ((n-4)/3) baseFive
  else extend (n/3) baseTwo

def Permit (b : Bool) (f : List Frame) := b=true → rightHanded f
def Kit (b : Bool) (n k : Nat) (f : List Frame) :=
  f.length=k ∧ Permit b f ∧ Band (canvas f) ∧ Keeps n (canvas f) ∧ ∃ s,f=pivot::s

theorem origin_one (b : Bool) : Kit b 1 12 baseOne :=
  ⟨rfl,fun _ => baseOne_pure,baseOne_band,dialOne,_,rfl⟩

theorem origin_two : Kit false 2 18 baseTwo :=
  ⟨rfl,(fun t => by cases t),baseTwo_band,dialTwo,_,rfl⟩

theorem origin_pure : Kit true 2 24 cycle24 :=
  ⟨rfl,fun _ => cycle24_pure,cycle24_band,cycle_two,_,rfl⟩

theorem origin_three (b : Bool) : Kit b 3 30 baseThree :=
  ⟨rfl,fun _ => baseThree_pure,baseThree_band,dialThree,_,rfl⟩

theorem origin_five : Kit true 5 42 baseFive :=
  ⟨rfl,fun _ => baseFive_pure,baseFive_band,dialFive,_,rfl⟩

theorem longer {b : Bool} (h : Kit b n k f) : Kit b (n+3) (24+k) (cycle24++f) := by
  obtain ⟨len,p,t,y,g,rfl⟩ := h
  refine ⟨by rw [List.length_append,len];rfl,?_,?_,cycle_three g y,?_⟩
  · intro a s u
    exact (List.mem_append.mp u).elim (cycle24_pure s) (p a s)
  · rw [canvas,List.map_append]
    exact belongs_band cycle24_band t
  exact ⟨_,rfl⟩

theorem raised {b : Bool} (h : Kit b n k f) (i : Nat) :
    Kit b (n+3*i) (24*i+k) (extend i f) := by
  induction i with
  | zero => simpa [extend] using h
  | succ i ih =>
    rw [extend,Nat.mul_succ,Nat.mul_succ,show n+(3*i+3)=n+3*i+3 by omega,
        show 24*i+24+k=24+(24*i+k) by omega]
    exact longer ih

theorem works (b : Bool) (n : Nat) : Kit b (n+1) (count b n) (schedule b n) := by
  unfold schedule
  split
  · rw [show count b n=24*(n/3)+12 by unfold count;split <;> omega,
        show n+1=1+3*(n/3) by omega]
    exact raised (origin_one b) (n/3)
  split
  · rw [show count b n=24*(n/3)+30 by unfold count;split <;> omega,
        show n+1=3+3*(n/3) by omega]
    exact raised (origin_three b) (n/3)
  split
  next h =>
    subst b
    split
    next u => subst n;exact origin_pure
    rw [show count true n=24*((n-4)/3)+42 by unfold count;split <;> omega,
        show n+1=5+3*((n-4)/3) by omega]
    exact raised origin_five ((n-4)/3)
  next h =>
    cases b
    · rw [show count false n=24*(n/3)+18 by simp [count];omega,
          show n+1=2+3*(n/3) by omega]
      exact raised origin_two (n/3)
    exact (h rfl).elim

end Xinghan.Marked.Listen.Hear.Census.Turn
