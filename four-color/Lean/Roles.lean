import Shadow

/-!
# 五步闭合时被触及的角色

角色取每一步重新对齐后的名字。这里仅讨论一个固定顶点的角色，
不假定它在五个时刻都属于同一个双色分量。
-/
namespace Xinghan.Roles

open Xinghan.Shadow
open Xinghan.Shadow.Ink
open Classical

def Step (i j : Ink) (touch : Prop) : Prop :=
  if touch then (i = A ∧ j = A) ∨ (i = C ∧ j = D) else j = rev i

theorem touched {i j : Ink} {a : Prop} (h : Step i j a) (ha : a) :
    (i = A ∧ j = A) ∨ (i = C ∧ j = D) := by
  simpa only [Step,ite_eq_left ha] using h

/-- 当前既不是 A 也不是 C，就只能按逆置换前进。 -/
theorem passive {i j : Ink} {a : Prop} (h : Step i j a) (na : i ≠ A) (nc : i ≠ C) :
    j = rev i := by
  have off : ¬ a := fun ha => (touched h ha).elim (fun p => na p.1) (fun p => nc p.1)
  simpa only [Step,ite_eq_right off] using h

/-- 唯一可以在下一步成为 C 的角色是 B。 -/
theorem before_c {i : Ink} {a : Prop} (h : Step i C a) : i = B := by
  have off : ¬ a := by
    intro ha
    rcases touched h ha with ⟨_,bad⟩ | ⟨_,bad⟩ <;> cases bad
  have eq : C = rev i := by simpa only [Step,ite_eq_right off] using h
  exact (tau_rev i).symm.trans (congrArg tau eq.symm)

/-- 以 C 被触及会强制 C → D → B → C。剩下两步若要回到 C，
    中间必须为 B；但从 C 只可能走到 A 或 D。 -/
theorem never_c {i j k l m : Ink} {a b c d e : Prop}
    (h0 : Step i j a) (h1 : Step j k b) (h2 : Step k l c)
    (h3 : Step l m d) (h4 : Step m i e) (first : a) : i = A := by
  rcases touched h0 first with ⟨hi,_⟩ | ⟨rfl,rfl⟩
  · exact hi
  have hk : k = B := passive h1 (fun h => nomatch h) (fun h => nomatch h)
  subst k
  have hl : l = C := passive h2 (fun h => nomatch h) (fun h => nomatch h)
  have hm := before_c h4
  subst l m
  by_cases hit : d
  · rcases touched h3 hit with ⟨bad,_⟩ | ⟨_,bad⟩ <;> cases bad
  · have bad : B = A := by simpa only [Step,ite_eq_right hit,rev] using h3
    cases bad

end Xinghan.Roles
