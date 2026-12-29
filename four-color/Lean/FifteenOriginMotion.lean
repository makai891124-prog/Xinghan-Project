import FifteenOriginPrefix

/-!
把记录的两列位移还原为有符号二倍面积。只知道首尾位移为零，不等于这个整数为零。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S : Type} {n : Nat} {a : Nat → S} {u v : Nat → Int} {x y : S → Int}

def swept (n : Nat) (u v : Nat → Int) :=
  plusInt n (fun i => plusInt i u * v i - u i * plusInt i v)

theorem equal_sum (f g : Nat → Int) (h : ∀ i, i<n → f i=g i) :
    plusInt n f = plusInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [plusInt,plusInt,ih (fun i z => h i (by omega)),h k (by omega)]

theorem piece (z : Fits a u n x) (t : Fits a v n y) (i : Nat) (m : i<n) :
    plusInt i u * v i - u i * plusInt i v =
      det (fun j => x j + -x (a 0)) (fun j => y j + -y (a 0)) (a i) (a (i+1)) := by
  rw [displace z _ (by omega),displace t _ (by omega),← z i m,← t i m]
  simp only [det, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
  omega

theorem sweep_eq (h : 0 < n) (p : Fin n → S)
    (z : Fits (cyclic h p) u n x) (t : Fits (cyclic h p) v n y) :
    swept n u v = twiceArea h p x y := by
  rw [← closed_shift h p x y (-x (cyclic h p 0)) (-y (cyclic h p 0))]
  exact equal_sum _ _ (piece z t)

def traceOf (a : Nat → S) (x : S → Int) (i : Nat) := x (a (i+1)) - x (a i)

theorem recorded (a : Nat → S) (x : S → Int) (n : Nat) :
    Fits a (traceOf a x) n x := fun _ _ => rfl

theorem from_time (h : 0 < n) (p : Fin n → S) (x y : S → Int) :
    swept n (traceOf (cyclic h p) x) (traceOf (cyclic h p) y) = twiceArea h p x y :=
  sweep_eq h p (recorded _ _ _) (recorded _ _ _)

theorem from_observations (h : 0 < n) (p : Fin n → S)
    (z : Agrees (cyclic h p) u n) (t : Agrees (cyclic h p) v n) :
    ∃ x y, Fits (cyclic h p) u n x ∧ Fits (cyclic h p) v n y ∧
      swept n u v = twiceArea h p x y := by
  obtain ⟨x,a⟩ := reconstruct.mpr z
  obtain ⟨y,b⟩ := reconstruct.mpr t
  exact ⟨x,y,a,b,sweep_eq h p a b⟩

end Xinghan.Marked.Moving
