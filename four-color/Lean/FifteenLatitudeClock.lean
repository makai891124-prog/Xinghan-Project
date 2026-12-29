import FifteenLatitudeExact

/-!
沿用旧推演的四象限编号。记录斜走步数 m 和总步数 l，状态改变为 2m−l 模四。角度状态由整数差决定，不需要逐层存储。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

def slideAt (c : Nat → Fin n) (l : Nat) : Int := if c l = c (l+1) then 0 else 1
def slants (c : Nat → Fin n) (l : Nat) := Compass.plusInt l (slideAt c)
def displacement (c : Nat → Fin n) (l : Nat) := 2*slants c l-(l:Int)

theorem interval (c : Nat → Fin n) (l : Nat) :
    0≤slants c l ∧ slants c l ≤ (l:Int) := by
  unfold slants
  induction l with
  | zero => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | succ l ih => rw [Compass.plusInt,slideAt]; split <;> omega

theorem updated (x y : Fin n) (w : Color) :
    OriginTurn.tag (advance x y w) =
      (OriginTurn.tag w + (if x=y then -1 else 1))%4 := by
  by_cases e : x=y
  · rw [advance,ite_eq_left e,ite_eq_left e]
    exact OriginTurn.angle .minus w
  rw [advance,ite_eq_right e,ite_eq_right e]
  exact OriginTurn.angle .plus w

theorem sum_at (c : Nat → Fin n) (w : Color) (l : Nat) :
    OriginTurn.tag (spin c w l) = (OriginTurn.tag w + displacement c l)%4 := by
  have z := OriginTurn.bounds w
  unfold displacement slants
  induction l with
  | zero => simp only [spin,Compass.plusInt]; omega
  | succ l ih =>
    rw [spin,updated,ih,Compass.plusInt,slideAt]
    split <;> omega

theorem return_pair (c : Nat → Fin n) (w : Color) (l : Nat) :
    spin c w l=w ↔ displacement c l % 4 = 0 := by
  have z := OriginTurn.bounds w
  constructor
  · intro e
    have m := sum_at c w l
    rw [e] at m
    omega
  intro e
  apply OriginTurn.inject
  rw [sum_at]
  omega

theorem same_return {d : Nat → Fin n} {s l : Nat} (w : Color) :
    spin c w s=spin d w l ↔ (displacement c s - displacement d l)%4=0 := by
  constructor
  · intro e
    have m := congrArg OriginTurn.tag e
    rw [sum_at,sum_at] at m
    omega
  intro e
  apply OriginTurn.inject
  rw [sum_at,sum_at]
  omega

end Xinghan.Marked.Latitude
