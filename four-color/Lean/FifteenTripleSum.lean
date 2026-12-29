import FifteenTripleMode

/-!
三根接线只求和一次。三线守恒留下六个坐标，可以按三个起点和两个方向分别求和。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

open Mode

def total3 (F : P → Q) : Q := F .z + F .a + F .b

theorem integrated (n : (legs v).Nodup) (F : P → P → P → Q) :
    read (legs v) (fun k => F (k v.1) (k v.2.1) (k v.2.2)) bare =
    total3 (fun x => total3 (fun y => total3 (F x y))) := by
  simp [legs] at n
  obtain ⟨⟨l,r⟩,w⟩ := n
  simp only [legs,read,bare,step_zero,put_at,put_off (Ne.symm l),put_off (Ne.symm r),put_off (Ne.symm w),total3]

theorem line (F : P → P → P → Q) (x : P)
    (h : ∀ y u, ¬distinct x y u → F x y u = 0) :
    total3 (fun y => total3 (F x y)) =
    F x (x+P.a) (x+P.b) + F x (x+P.b) (x+P.a) := by
  cases x <;>
    simp (disch := (unfold distinct; decide)) only [total3,h,pz,add0,zero_add,
      show P.a+P.a=P.b from rfl,show P.b+P.a=P.z from rfl,
      show P.a+P.b=P.z from rfl,show P.b+P.b=P.a from rfl]
  rw [plusQ]

theorem six (n : (legs v).Nodup) (F : P → P → P → Q)
    (h : ∀ x y u, ¬distinct x y u → F x y u = 0) :
    read (legs v) (fun k => F (k v.1) (k v.2.1) (k v.2.2)) bare =
    total3 (fun x => F x (x+P.a) (x+P.b) + F x (x+P.b) (x+P.a)) := by
  simp only [integrated n, line F _ (h _)]

def trace3 (m : Mode) : Q :=
  total3 (fun x => amp m x .a + amp m x .b)

theorem trace_off : trace3 off = 0 := by simp [trace3,total3,amp]

theorem traced (r j : P) :
    trace3 (live r j) = if r=.z ∧ j≠.z then 1 else 0 := by
  have h (x : P) : amp (live r j) x .a + amp (live r j) x .b =
      exp (r*x) * (exp j + exp (-j)) := by
    rw [amp,amp,timesa,timesb,exp_add,exp_add,splash]
  simp only [trace3,total3,h]
  by_cases k : j=.z
  · subst j
    simp [show -P.z=P.z from rfl,doubleQ,mul0]
  simp only [two j k,mul1,timesz,timesa,timesb,exp_zero,three]
  simp [k]

end Xinghan.Marked.Triple
