import FifteenListenHeavy

/-!
事先定好每一份独立副本上的内外加点。每题从同一份原始记录开始算新增圆点。二十四问、五十四点同时最优，任意长的固定题目表都要付到这个总价。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}
open DASFoundations

theorem payable (ts : List Probe) :
    paid (subset .z ts)+paid (subset .a ts)+paid (subset .b ts)=paid ts := by
  induction ts with
  | nil => rfl
  | cons u ts ih =>
    have a (r : P) : subset r (u::ts) =
        if focus u=r then u :: subset r ts else subset r ts := by simp [subset,List.filter_cons]
    have y (l) : paid (u::l)=fee u+paid l := by simp [paid]
    cases e : focus u <;> simp [a,e,y] <;> omega

theorem each_group {ts : List Probe} (p : scheme ts) :
    21 ≤ paid (subset .z ts) ∧ 16 ≤ paid (subset .a ts) ∧ 17 ≤ paid (subset .b ts) := by
  have e (r : P) := expense (subset r ts) (dots (-r)) (by
    intro u hu
    have t : focus u=r := of_decide_eq_true (List.mem_filter.mp hu).2
    rw [charge_fee,t])
  have x := e .z
  have y := e .a
  have j := e .b
  have := heavy p
  have := eight p .a
  have := eight p .b
  simp only [show -P.z=P.z from rfl,show -P.a=P.b from rfl,show -P.b=P.a from rfl,
    dots] at x y j
  omega

theorem cheapest {ts : List Probe} (p : scheme ts) : 54 ≤ paid ts := by
  have := each_group p
  have := payable ts
  omega

theorem double_minimum : scheme plan24 ∧ plan24.length=24 ∧ paid plan24=54 ∧
    (∀ ts, scheme ts → plan24.length≤ts.length ∧ paid plan24 ≤ paid ts) :=
  ⟨enough,rfl,rfl,fun _ h => ⟨minimum h,cheapest h⟩⟩

end Xinghan.Marked.Listen
