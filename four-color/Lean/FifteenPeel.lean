import FifteenLastDot

/-!
两侧继续同样的圆盘、拉链和三角展开。在锚不变的坐标中，
新圆盘的变量 t 必须自带一份 t。对它求和，从其余因子的次数里扣二。
最高次的二元斜率条件在这一步仍保留。任意多次按同一规则消去。
-/

namespace Xinghan.Marked
open Q

variable {n d : Nat}

def capRead (f : Points (n+1) → Q) (x : Points n) :=
  fieldSum fun t => t * f (.cons t x)

theorem cap_linear (f g : Points (n+1) → Q) :
    capRead (fun x => f x + g x) = fun x => capRead f x + capRead g x := by
  funext x
  simp only [capRead,splash,field_add]

theorem cap_scale (a : Q) (f : Points (n+1) → Q) :
    capRead (fun x => a * f x) = fun x => a * capRead f x := by
  funext x
  unfold capRead
  rw [← field_scale]
  congr 1
  funext t
  rw [← massoc,prodQ t,massoc]

def cupSum (i : Nat) := fieldSum fun t => raisedQ t (i+1)

theorem cap_mono (i : Nat) (p : Powers n) :
    capRead (nmul (.cons i p)) = fun x => cupSum i * nmul p x := by
  funext x
  unfold capRead cupSum
  rw [prodQ,← field_scale]
  congr 1
  funext t
  rw [nmul,← massoc,prodQ,raisedQ]

theorem pay_blank (n d : Nat) : Pay n d (fun _ => 0) := by
  by_cases eq : d = 0
  · subst d
    have b := Pay.full (blanks n) (k:=0) (blanks_wt n)
    simpa only [doubleQ] using Pay.add b b
  simpa only [zero_mul] using Pay.low (n:=n) (k:=d) (blanks n) 0 (by rw [blanks_wt]; omega)

theorem cap_drop {f : Points (n+1) → Q} (a : Pay (n+1) (d+2) f) :
    Pay n d (capRead f) := by
  have plain (i : Nat) (p : Powers n) (h : wt (.cons i p) = d+2) :
      Pay n d (capRead (nmul (.cons i p))) := by
    rw [cap_mono]
    simp only [wt] at h
    match i with
    | 0 => simpa only [show cupSum 0 = 0 from rfl,zero_mul] using pay_blank n d
    | 1 => simpa only [show cupSum 1 = 0 from rfl,zero_mul] using pay_blank n d
    | 2 =>
      rw [show cupSum 2 = 1 from rfl]
      simpa only [one_mul] using Pay.full p (k:=d) (by omega)
    | i+3 =>
      exact Pay.low _ _ (by omega)
  induction a with
  | full p h => cases p with | cons i t => exact plain i t h
  | low p c h =>
    cases p with
    | cons i t =>
      rw [cap_scale,cap_mono]
      simp only [wt] at h
      by_cases e : i < 2
      · have k : cupSum i = 0 := by
          match i with
          | 0 | 1 => rfl
          | _+2 => omega
        simpa only [k,zero_mul,mul0] using pay_blank n d
      simp only [← massoc]
      exact Pay.low _ _ (by omega)
  | add _ _ u v =>
    rw [cap_linear]
    exact .add u v

def closeCups (n : Nat) : (r : Nat) → (Points (n+r) → Q) → Points n → Q
  | 0, f => f
  | r+1, f => closeCups n r (capRead f)

theorem cups_pay (r : Nat) {f : Points (n+r) → Q} (a : Pay (n+r) (d+2*r) f) :
    Pay n d (closeCups n r f) := by
  induction r with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,closeCups] using a
  | succ r ih =>
    rw [closeCups]
    apply ih
    apply cap_drop
    rw [show d+2*(r+1) = d+2*r+2 by omega] at a
    exact a

end Xinghan.Marked
