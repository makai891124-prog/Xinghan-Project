import FifteenOriginAxes

/-!
整数图形放大后，给每个坐标分量加 0 或 1。设原来两点间每个分量差的绝对值至多 m。放大倍数至少 4m+3 时，所有严格的三点转向仍然保持。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S : Type} {x y : S → Int} {m r : Int} {i j k : S} {A : S → S → Prop}

def Inside (m a : Int) := -m ≤ a ∧ a ≤ m

theorem small {a b : Int} (h : Inside m a) (z : Inside 1 b) :
    Inside m (a*b) := by
  unfold Inside at *
  have q : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases q with rfl|rfl|rfl <;> simp [Int.mul_neg] <;> omega

def wedge (a b c d : Int) := a*d - c*b
def err (a b c d u v w z : Int) := a*z + d*u - c*v - b*w

theorem quadratic (a b c d u v w z : Int) :
    wedge (r*a+u) (r*b+v) (r*c+w) (r*d+z) =
    r*(r*wedge a b c d + err a b c d u v w z) + wedge u v w z := by
  simp only [wedge,err,Int.mul_add,Int.mul_sub,Int.mul_left_comm,Int.mul_comm]
  omega

theorem inc (a e f : Int) (m0 : 0≤m) (s : 4*m+3≤r)
    (p : 0<a) (h : -4*m≤e) (t : -2≤f) :
    0 < r*(r*a+e)+f := by
  have h₁ := Int.mul_le_mul_of_nonneg_left (by omega : 1≤a) (by omega : 0≤r)
  rw [Int.mul_one] at h₁
  have h₂ := Int.mul_le_mul_of_nonneg_left (by omega : 1≤r*a+e) (by omega : 0≤r)
  rw [Int.mul_one] at h₂
  omega

theorem preserve_positive {a b c d u v w z : Int} (s : 4*m+3≤r)
    (ha : Inside m a) (hb : Inside m b) (hc : Inside m c) (hd : Inside m d)
    (hu : Inside 1 u) (hv : Inside 1 v) (hw : Inside 1 w) (hz : Inside 1 z)
    (h : 0<wedge a b c d) : 0<wedge (r*a+u) (r*b+v) (r*c+w) (r*d+z) := by
  have e1 := small ha hz
  have e2 := small hd hu
  have e3 := small hc hv
  have e4 := small hb hw
  have f1 := small hu hz
  have f2 := small hw hv
  unfold Inside at *
  rw [quadratic]
  exact inc _ _ _ (by omega) s h (by unfold err; omega) (by unfold wedge; omega)

end Xinghan.Marked.Moving
