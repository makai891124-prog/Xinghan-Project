import FifteenDiamondTile

/-!
两份记录的乘积权重各自分为共同的部分和有方向的部分。
四条斜边的带号和为零时相消，否则只留下共同部分。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

def sign : Side → P
  | A | D => .a
  | B | C => .b
  | .Z | port => .z

def signed (l : List Edge) (d : Edge → P) := charge l (fun e => d e * sign e.2)

def turnSum (i : Nat) := signed (inside i)

theorem turn_eq (i : Nat) (d : Edge → P) : turnSum i d =
    d (i,A) + (-(d (i,B)) + (-(d (i,C)) + d (i,D))) := by
  simp only [turnSum,signed,inside,charge,sign,timesa,timesb,timesz,zp]

theorem face (x t : P) (w : Edge) : paint x t w = x + sign w.2 * t := by
  obtain ⟨i,k⟩ := w
  cases k <;> simp only [paint,sign,atimes,btimes,ztimes,zp]

theorem both (s : List Edge) (d : Edge → P) (x t : P) :
    weight s d (paint x t) = exp (charge s d * x) * exp (signed s d * t) := by
  unfold signed
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [weight,ih,face,distpr,exp_add,swapMul,charge,charge,distp,distp,exp_add,exp_add]
    have assoc (r u v : P) : r*(u*v)=r*u*v := by cases r <;> cases u <;> cases v <;> rfl
    rw [assoc]

theorem pair_value (i : Nat) (d : Edge → P) (x : P) :
    weight (inside i) d (paint x .a) + weight (inside i) d (paint x .b) =
    if turnSum i d = .z then 0 else exp (charge (inside i) d * x) := by
  rw [both,both,timesa,timesb,← splash]
  change _ * (exp (turnSum i d) + exp (-(turnSum i d))) = _
  split
  next h => rw [h,show -P.z=P.z from rfl,doubleQ,mul0]
  next h => rw [two _ h,mul1]

end Xinghan.Marked.Diamond
