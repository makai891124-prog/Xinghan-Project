import SixSync

/-!
# 穿过同一三角面的时间差

把每次是否被命中还原成相邻的两次角色。下面两个整数表达式
分别沿外点到翻向点、初始 B 到初始 C 读数。
-/

namespace Xinghan.Joint
open Classical
open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink
open Xinghan.Ten (Time stamp)

def pulseAt (g : Time → Ink) (t : Time) :=
  (g t = A ∧ g (t+1) = A) ∨ (g t = C ∧ g (t+1) = D)

noncomputable def unitOf (p : Prop) : Int := if p then 1 else 0

noncomputable def passEdge (u y : Time → Ink) : Int :=
  unitOf (stamp u 4) * (unitOf (¬ pulseAt y 4) -
    unitOf (stamp u 1) * unitOf (¬ pulseAt y 1)) +
  unitOf (pulseAt u 4) * unitOf (y 6 = A) +
  unitOf (pulseAt u 5) * unitOf (¬ pulseAt y 7)

noncomputable def innerEdge (y z : Time → Ink) : Int :=
  unitOf (stamp y 5 ∧ stamp z 3) - unitOf (stamp y 3 ∧ pulseAt z 4)

end Xinghan.Joint
