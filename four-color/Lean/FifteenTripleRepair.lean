import FifteenTriplePlace

/-!
不预先指定任一边的颜色。给定两份在标准边界读数非零的内部点表，直接在三根共用线上写点，额外代价至多三。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}
variable {j k : P} {a b' : Nat}

open Mode

def tip (r j : P) : Star P :=
  if j=.z then (-r+P.b,P.a,P.z) else (-r,P.z,P.z)

def toll (r j : P) := if r=.z ∧ j=.z then 3 else dots (-r)

def hit (r j : P) (h : Star P) :=
  h.1+(h.2.1+h.2.2)+r=.z ∧ h.2.1+ -h.2.2+j≠.z

instance (r j : P) (h : Star P) : Decidable (hit r j h) := by unfold hit; infer_instance

theorem tip_awake (r j : P) : hit r j (tip r j) := by
  unfold hit tip
  cases r <;> cases j <;> decide

theorem tip_cost (r j : P) : cost (tip r j) = toll r j := by
  unfold cost tip toll
  cases r <;> cases j <;> decide

theorem computed (p : Join s t f g v)
    (a : sample s f v d = exp j) (w : sample t g v d = exp k) :
    score (f++g) d = if hit (charge s d+charge t d) (j+k) (face v d) then 1 else 0 := by
  rw [glue_live p (active a) (active w)]
  rfl

theorem connections (p : Join s t f g v)
    (a : sample s f v d = exp j) (w : sample t g v b = exp k) (h : Star P) :
    score (f++g) (joinDots v s t d b h) =
      if hit (charge s d+charge t b) (j+k) h then 1 else 0 := by
  have l := p.left_agrees h d b
  have r := p.right_agrees h d b
  rw [computed p ((same_reading l).trans a) ((same_reading r).trans w),
    same_charge l,same_charge r,p.actual_face]

def repair (v : Star E) (s t : List E) (f g : List (Star E)) (d b : E → P) :=
  joinDots v s t d b (tip (charge s d+charge t b)
    (unpack (sample s f v d) + unpack (sample t g v b)))

theorem build (p : Join s t f g v)
    (a : sample s f v d = exp j) (w : sample t g v b = exp k) :
    score (f++g) (repair v s t f g d b) = 1 ∧
    mass (names (f++g)) (repair v s t f g d b) =
      mass s d+mass t b+toll (charge s d+charge t b) (j+k) := by
  rw [repair,a,w,unpack,unpack,connections p a w,ite_eq_left (tip_awake _ _),p.price,tip_cost]
  exact ⟨rfl,rfl⟩

end Xinghan.Marked.Triple
