import FifteenReachHidden

/-!
以 ε²=0 同时保留函数值和一个一阶系数。右端换名对两个系数分别作域平方，和在环内平方是两件不同的事。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

abbrev Jet := Q × Q
def b : Q := exp .a
def c : Q := exp .b
def add (x y : Jet) : Jet := (x.1+y.1,x.2+y.2)
def mul (x y : Jet) : Jet := (x.1*y.1,x.1*y.2+x.2*y.1)
def bar (x : Jet) : Jet := (x.1*x.1,x.2*x.2)
def jet (x : Q) : Jet := (x,x*x)
def lo (x : Jet) := echo x.1
def hi (x : Jet) := echo x.2

theorem sq_add (p q : Q) : (p+q)*(p+q)=p*p+q*q := by
  rw [spread,splash,splash,prodQ q p,assocQ,← assocQ (p*q) (p*q),doubleQ,zero_add]

theorem jet_add (p q : Q) : jet (p+q) = add (jet p) (jet q) := by
  simp [jet,add,sq_add]

theorem mul_comm (x y : Jet) : mul x y=mul y x := by
  simp only [mul]
  rw [prodQ x.1,prodQ x.1,prodQ x.2,plusQ]

theorem mul_assoc (x y z : Jet) : mul (mul x y) z=mul x (mul y z) := by
  simp only [mul,spread,splash,massoc,assocQ]

theorem mul_add (x y z : Jet) : mul x (add y z)=add (mul x y) (mul x z) := by
  simp only [mul,add,splash]
  rw [swapAdd (x.1*y.2) (x.1*z.2) (x.2*y.1) (x.2*z.1)]

theorem add_mul (x y z : Jet) : mul (add x y) z=add (mul x z) (mul y z) := by
  rw [mul_comm,mul_add,mul_comm z x,mul_comm z y]

theorem hi_add (x y) : hi (add x y)=hi x+hi y := echo_add _ _

theorem square (x : Jet) : mul x x=(x.1*x.1,0) := by
  simp [mul,prodQ x.2 x.1]

theorem bar_mul (x y : Jet) : bar (mul x y)=mul (bar x) (bar y) := by
  simp only [bar,mul,sq_add]
  rw [swapMul x.1 y.1 x.1 y.1,swapMul x.1 y.2 x.1 y.2,swapMul x.2 y.1 x.2 y.1]

theorem triple :
    add (add (jet 1) (jet b)) (jet c)=(0,0) ∧
    add (add (mul (jet 1) (jet b)) (mul (jet 1) (jet c))) (mul (jet b) (jet c))=(0,1) ∧
    mul (mul (jet 1) (jet b)) (jet c)=(1,0) := by exact ⟨rfl,rfl,rfl⟩

def totalQ : List Q → Q
  | [] => 0
  | x::l => x+totalQ l

def liftAll : List Q → Jet
  | [] => (1,0)
  | x::l => mul (jet x) (liftAll l)

theorem lift_formula (s : List Q) : liftAll s=(product s,product s*totalQ s) := by
  induction s with
  | nil => simp [liftAll,totalQ,product]
  | cons x l ih =>
    simp only [liftAll,product,totalQ,ih,mul,jet,splash]
    rw [massoc x x,prodQ x (product l),← massoc x (product l) (totalQ l),plusQ]
    congr 2
    all_goals simp only [massoc,prodQ (product l) x]

theorem jet_weight (f s : List Q) :
    mul (liftAll f) (liftAll s)=
    (product f*product s,product f*(product s*(totalQ f+totalQ s))) := by
  simp only [lift_formula,mul,splash,massoc]
  rw [prodQ (totalQ f) (product s),plusQ]

end Xinghan.Marked.Contact.Span.Reach.Tangent
