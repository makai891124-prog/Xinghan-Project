import FifteenListenMemory

/-!
总余数是第一个开关。被选中后，亮灭就是四个非零域元上的二元线性测量。允许把测量延伸到含零元的空间。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}
open DASFoundations

/-- A fresh internal increment and a fresh choice of dots on the three common wires. -/
structure Probe where
  inside : Table
  cap3 : Star P

def mirror (u : Probe) := save u.inside
def focus (u : Probe) := bucket u.cap3 + -(mirror u).total
def phase (u : Probe) := u.cap3.2.1 + -u.cap3.2.2
def askAt (d : Table) (u : Probe) := version (add d u.inside) u.cap3

structure Vec where
  x0 : Q
  x1 : Q
  x2 : Q
  x3 : Q
  deriving DecidableEq, Repr

def lift (x : State) : Vec := ⟨exp x.core,exp x.first,exp x.second,exp x.third⟩
def link (v w : Vec) : Vec := ⟨v.x0+w.x0,v.x1+w.x1,v.x2+w.x2,v.x3+w.x3⟩

def apply4 (v : Vec) (w : State) := v.x0*exp w.core + (v.x1*exp w.first +
    (v.x2*exp w.second+v.x3*exp w.third))

def ray (v : Vec) (u : Probe) := (bits (exp (phase u) * apply4 v (mirror u))).2

theorem added (v w : Vec) (u : Probe) :
    ray (link v w) u = xor (ray v u) (ray w u) := by
  have a : apply4 (link v w) (mirror u) = apply4 v (mirror u) + apply4 w (mirror u) := by
    simp only [apply4,link,spread]
    rw [swapAdd (v.x2 * _),swapAdd (v.x1 * _),swapAdd (v.x0 * _)]
  rw [ray,a,splash,qbits]
  rfl

theorem under_lamp (s : P) (x : Q) (h : Star P) :
    line (pack s x) h=.hi ↔ bucket h=s ∧ (bits (exp (h.2.1 + -h.2.2) * x)).2 = true := by
  cases x with
  | dark =>
    rw [pack,line_off]
    rw [show dark=0 from rfl,mul0]
    simp [show bits 0=(false,false) from rfl]
  | exp i =>
    rw [pack,line_live,hit,bucket,← exp_add]
    have q (k : P) : (bits (exp k)).2 = true ↔ k≠.z := by cases k <;> decide
    rw [q,← cancelp (-(h.1+(h.2.1+h.2.2))) s,← invp]
    have n (v : P) : -v=.z ↔ v=.z := by cases v <;> decide
    rw [n]

theorem beam (d : Table) (u : Probe) :
    askAt d u=.hi ↔ focus u=(save d).total ∧ ray (lift (save d)) u=true := by
  rw [askAt,version,summary_eq,moves,answer,under_lamp]
  have e (m n w : P) : m=n+w ↔ m+ -w=n := by cases m <;> cases n <;> cases w <;> decide
  apply Iff.intro
  · rintro ⟨l,p⟩
    exact ⟨(e ..).mp l,p⟩
  rintro ⟨l,p⟩
  exact ⟨(e ..).mpr l,p⟩

end Xinghan.Marked.Listen
