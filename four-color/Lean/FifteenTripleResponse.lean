import FifteenTripleSum

/-!
点乘两张三线表和关闭边界的精确算法。两个活的读法相乘只须把两对指数对应相加。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

open Mode

omit [DecidableEq E] in
theorem gate (v : Star E) (c : E → P) :
    test [v] c = if exp (c v.1)+exp (c v.2.1)+exp (c v.2.2)=0 then 1 else 0 := by
  simp [test]

def raw (m : Mode) (x y u : P) : Q :=
  amp m x (y + -x) * (if exp x+exp y+exp u=0 then 1 else 0)

theorem raw_ok (m : Mode) (x : P) {h : P} (a : h ≠ .z) :
    raw m x (x+h) (x + -h) = amp m x h := by
  have p : exp x+exp (x+h)+exp (x + -h) = 0 := by
    revert a; cases x <;> cases h <;> decide
  simp only [raw,ite_eq_left p,mul1]
  rw [addp x h,assocp,pn,zp]

theorem bare_trace (n : (legs v).Nodup) (m : Mode) :
    read (legs v) (response v m) bare = trace3 m := by
  have h (x y w : P) (t : ¬distinct x y w) : raw m x y w = 0 := by
    rw [raw,ite_eq_right (mt (sum_zero_iff _ _ _).mp t),mul0]
  have eq : response v m = fun k => raw m (k v.1) (k v.2.1) (k v.2.2) := by
    funext u
    simp only [response,raw,gate]
  rw [eq,six n _ h]
  apply congrArg total3
  funext x
  congr 1
  · exact raw_ok m x (h := .a) (by decide)
  · exact raw_ok m x (h := .b) (by decide)

def both : Mode → Mode → Mode
  | live r i, live q j => live (r+q) (i+j)
  | _, _ => off

theorem evaluate_both (m n : Mode) (x h : P) :
    amp (both m n) x h = amp m x h * amp n x h := by
  cases m <;> cases n <;> simp only [amp,both,mul0,zero_mul]
  rw [distp,distp,twist,exp_add]

omit [DecidableEq E] in
theorem combined (v : Star E) (m n : Mode) (c : E → P) :
    response v m c * response v n c = response v (both m n) c := by
  have k : test [v] c * test [v] c = test [v] c := by
    unfold test; split <;> simp
  simp only [response,evaluate_both,swapMul _ (test [v] c) _ (test [v] c),k]

end Xinghan.Marked.Triple
