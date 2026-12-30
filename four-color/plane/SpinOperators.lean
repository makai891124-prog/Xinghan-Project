import MatchExact

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin


/-- Integer-indexed columns, with rational entries for diagonal separation. -/
abbrev Column := ℤ → ℚ
abbrev Op := AddMonoid.End Column

def shade (t : Bool) : ℚ := if t then -1 else 1

def oddLevel (h : ℤ) : Bool := decide (h % 2 = 1)

def entry (h : ℤ) : ℚ := shade (oddLevel h) * (h+1)

def X : Op := AddMonoidHom.mk' (fun v : Column => fun h => 2 * entry h * v h)
  (by intro a b; funext h; simp [mul_add])

def Y : Op := AddMonoidHom.mk' (fun v : Column => fun h : ℤ =>
      (h+2 : ℚ) * v (h+1) - h * v (h-1))
  (by intro a b; funext h; simp only [Pi.add_apply]; ring)

def takeStep (c : Hue) (v : Column) (h : ℤ) : ℚ :=
  if c.1 = oddLevel h then
    (h+2 : ℚ) * (v h + shade c.2 * v (h+1))
  else
    -(h : ℚ) * (v h + shade c.2 * v (h-1))

def Q (c : Hue) : Op := AddMonoidHom.mk' (takeStep c) (by
  intro a b
  funext h
  simp only [takeStep,Pi.add_apply]
  split <;> ring)

lemma x_eval (v : Column) (h : ℤ) : X v h = 2 * entry h * v h := rfl

lemma y_eval (v : Column) (h : ℤ) :
    Y v h = (h+2 : ℚ) * v (h+1) - h * v (h-1) := rfl

lemma q_eval (c : Hue) (v : Column) (h : ℤ) : Q c v h = takeStep c v h := rfl

lemma compose (a b : Op) (v : Column) : (a*b) v = a (b v) := rfl

lemma next_odd (h : ℤ) : oddLevel (h+1) = !oddLevel h := by
  apply Bool.eq_iff_iff.mpr
  simp only [oddLevel,decide_eq_true_eq,Bool.not_eq_true', decide_eq_false_iff_not]
  omega

lemma prev_odd (h : ℤ) : oddLevel (h-1) = !oddLevel h := by
  apply Bool.eq_iff_iff.mpr
  simp only [oddLevel,decide_eq_true_eq,Bool.not_eq_true', decide_eq_false_iff_not]
  omega

lemma left_zero (c : Hue) (v : Column) (h : c.1 = true) : Q c v 0 = 0 := by
  simp [q_eval,takeStep,h,oddLevel]

end Spin

end Xinghan.Plane
