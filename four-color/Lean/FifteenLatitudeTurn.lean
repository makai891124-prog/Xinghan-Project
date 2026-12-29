import FifteenLatitudeRing

/-!
在一圈中改动第 x 个点。二值组号只在这里改变，第二位沿余下的链交替。相邻两圈改动点若同列或斜接，恰好由符号对顺转或逆转四分之一圈来延续。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

def odd (a : Nat) := decide (a%2=1)

theorem plus_one (a : Nat) : odd (a+1) = !odd a := by
  apply Bool.eq_iff_iff.mpr
  simp [odd]
  omega

theorem minus_one (o : n%2=1) : odd (n-1)=false := by
  simp [odd]
  omega

def base (r : Nat) (x i : Fin n) := if i=x then !odd r else odd r
def value (x : Fin n) (w : Color) (i : Fin n) :=
  if i=x then w.1 else w.2 ^^ odd (distance x i)

def advance (x y : Fin n) (w : Color) :=
  if x=y then MovingOrigin.cw w else MovingOrigin.ccw w

theorem at_cut (x : Fin n) (w : Color) : value x w x = w.1 := by simp [value]

theorem at_next (h : 2≤n) (x : Fin n) (w : Color) :
    value x w (successor x) = !w.2 := by
  rw [value,ite_eq_right (moves h _),young h]
  cases w.2 <;> rfl

theorem at_prev (o : n%2=1) (h : 2≤n) (w : Color) :
    value (successor i) w i = w.2 := by
  rw [value,ite_eq_right (Ne.symm (moves h _)),old rfl,minus_one o,Bool.xor_false]

theorem along {l : Nat} (h : 2≤n)
    (m : base l x i = base l x (successor i)) :
    value x w i ≠ value x w (successor i) := by
  have z := moves h i
  have a : i≠x := by
    rintro rfl
    simp [base,z] at m
  have b : successor i≠x := by
    rintro rfl
    simp [base,Ne.symm z] at m
  rw [value,value,ite_eq_right a,ite_eq_right b,farther b,plus_one]
  cases w.2 <;> cases odd (distance x i) <;> decide

theorem down (h : 2≤n) (o : n%2=1) (e : slope x y)
    (z : slope x j) (d : j≠y) :
    value y (advance x y w) j = !w.1 := by
  rcases e with rfl|rfl
  · rcases z with rfl|rfl
    · contradiction
    · rw [at_prev o h]; simp [advance,MovingOrigin.cw]
  rcases z with rfl|t
  · rw [at_next h]; simp [advance,moves h,MovingOrigin.ccw]
  exact False.elim (d (inject t).symm)

theorem up (h : 2≤n) (o : n%2=1) (e : slope x y)
    (z : slope i y) (d : i≠x) :
    (advance x y w).1 = !value x w i := by
  rcases e with rfl|rfl <;> rcases z with rfl|rfl
  · contradiction
  · rw [at_next h]; simp [advance,MovingOrigin.cw]
  · rw [at_prev o h]; simp [advance,moves h,MovingOrigin.ccw]
  contradiction

end Xinghan.Marked.Latitude
