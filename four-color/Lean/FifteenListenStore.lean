import FifteenListenChord

/-!
保留接线读法只要一个总余数和一个四元素域值。允许继续更改内部时，把域内和拆成四项，分别保留指数，可以继续拼接任意长的新历史。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}

structure State where
  total : P
  core : P
  first : P
  second : P
  third : P
  deriving DecidableEq, Repr

def save (d : Nat → P) : State :=
  ⟨charge inner d,key d base,key d red,key d jade,key d blue⟩

def merge (x y : State) : State :=
  ⟨x.total+y.total,x.core+y.core,x.first+y.first,x.second+y.second,x.third+y.third⟩

def sound (x : State) := exp x.core + (exp x.first + (exp x.second + exp x.third))

def answer (x : State) := pack x.total (sound x)

theorem cost_turn (s : List Nat) (d b : Nat → P) :
    charge s (add d b) = charge s d + charge s b := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [charge,charge,charge,ih]
    exact twist (d e) (b e) _ _

theorem moves (d b : Nat → P) : save (add d b)=merge (save d) (save b) := by
  simp only [save,cost_turn,additive,merge]

theorem summary_eq (d : Nat → P) : sealed d=answer (save d) := by
  have eq : sound (save d) = hear d := by
    simp only [save,sound,actual_key,summed,combine]
  rw [answer,eq]
  rfl

def readout (d : Nat → P) (h : Star P) := testAt inner web ports d h

theorem reading (d : Nat → P) (h : Star P) :
    readout d h=observe3 (answer (save d)) h := by
  rw [readout,real3 concrete,← summary_eq]
  rfl

def All (d b : Nat → P) := ∀ c h, readout (add d c) h = readout (add b c) h

theorem future (h : save d=save b) : All d b := by
  intro c t
  rw [reading,reading,moves,moves,h]

def version (d : Nat → P) (q : Star P) := line (sealed d) q

theorem recorded (d : Nat → P) (q : Star P) :
    version d q=binary (readout d q) := by
  rw [version,line,summary_eq,reading]

end Xinghan.Marked.Listen
