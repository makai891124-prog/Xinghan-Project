import FifteenDelta

/-!
16 顶点的同向方案和 26 顶点的交叉方案，不同的次数、不同的接线。
前者先在 15 号锚边放一颗点，之后剩下一次的次数预算相同。
只要后续读法在同一变量和同一组一次式中对应，就可逐项迁移。
-/

namespace Xinghan.Marked
open Q

def mixed26 (t : Q) :=
  let a := t + exp .a
  let u := 1 * 1 * 1 * 1 * 1 * 1
  let v := exp .a * exp .a * exp .a * exp .a * exp .a * exp .a
  let z := exp .b * exp .b * exp .b * exp .b
  let p := t * t * t * t
  let q := a * a * a * a
  let w := u * v * z * p * p * q
  w * w

def crossed26 : Points 1 → Q
  | .cons t .nil => mixed26 t

theorem sixteen_crossed (x : Points 1) :
    tagged (cloudAt before16) (fun _ => 1) x = crossed26 x := by
  match x with
  | .cons t .nil => rcases t with _|(_|_|_) <;> rfl

theorem common_transfer (d : Nat) :
    sameFuture (tagged (cloudAt before16) (fun _ => 1)) crossed26 d := by
  rw [funext sixteen_crossed]
  exact future_reflexive _ _

theorem cross26_edge : response crossed26 (fun _ => exp .a) = 1 := by decide

theorem dark26_edge : response dark26 (fun _ => exp .a) = 0 :=
  dark26_vanish (pay_fixed _ _)

theorem two_rows26 :
    response dark26 (fun _ => exp .a) * response light26 (fun _ => exp .a) +
    response crossed26 (fun _ => exp .a) * response crossed26 (fun _ => exp .a) = 1 := by
  rw [dark26_edge,cross26_edge,zero_mul,zero_add,mul1]

end Xinghan.Marked
