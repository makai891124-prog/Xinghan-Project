import SpinOperators

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin


/-- False preserves the first bit, true preserves the second bit. -/
def lane (b : Bool) (c : Hue) := if b then c.2 else c.1
def invert (b : Bool) (c : Hue) : Hue :=
  if b then (!c.1, c.2) else (c.1, !c.2)
def axis (b : Bool) : Op := if b then Y else X
def twist (a : Bool) (P : Op) : Op := if a then -P else P

lemma invert_twice (b : Bool) (c : Hue) : invert b (invert b c) = c := by
  cases b <;> simp [invert]

lemma lane_invert (b : Bool) (c : Hue) : lane b (invert b c) = lane b c := by
  cases b <;> simp [lane,invert]

lemma op_ext {L R : Op} (t : ∀ v : Column, ∀ h : ℤ, L v h = R v h) : L = R :=
  AddMonoidHom.ext (fun v => funext (t v))

lemma sub_eval (P R : Op) (v : Column) (h : ℤ) :
    (P-R) v h = P v h - R v h := rfl
lemma neg_eval (P : Op) (v : Column) (h : ℤ) :
    (-P) v h = -(P v h) := rfl

lemma pass_X (c : Hue) :
    X * Q c - Q (invert false c) * X =
    twist c.1 (Q (invert false c)) - twist c.1 (Q c) := by
  apply op_ext
  intro v h
  rcases c with ⟨x,y⟩
  cases x <;> cases y <;>
    simp only [twist,sub_eval,neg_eval,Bool.false_eq_true,ite_true,ite_false,compose,x_eval,q_eval,takeStep,entry,next_odd,prev_odd,invert,
       Int.cast_add,Int.cast_sub,Int.cast_one] <;>
    cases oddLevel h <;> simp [shade] <;> ring

lemma pass_Y (c : Hue) :
    Y * Q c - Q (invert true c) * Y =
    twist c.2 (Q (invert true c)) - twist c.2 (Q c) := by
  apply op_ext
  intro v h
  rcases c with ⟨x,y⟩
  cases x <;> cases y <;>
    simp only [twist,sub_eval,neg_eval,Bool.false_eq_true,ite_true,ite_false,compose,y_eval,q_eval,takeStep,next_odd,prev_odd,invert,
       Int.cast_add,Int.cast_sub,Int.cast_one] <;>
    cases oddLevel h <;> simp [shade] <;> ring

lemma pass (b : Bool) (c : Hue) :
    axis b * Q c - Q (invert b c) * axis b =
    twist (lane b c) (Q (invert b c)) - twist (lane b c) (Q c) := by
  cases b
  · exact pass_X c
  · exact pass_Y c

end Spin

end Xinghan.Plane
