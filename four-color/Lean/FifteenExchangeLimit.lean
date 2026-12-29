import FifteenExchangeCode

/-!
同一位置和所有一次变动不足以判断第六处。任何次序的完整消元都不能把第二份表缩成两行。
-/
namespace Xinghan.Marked.Exchange.Sixteen

open Q Pivot Wide

theorem window_of_code {w f : Nat → Nat → Bool}
    (sw : ∀ i j, w i j = w j i) (sf : ∀ i j, f i j = f j i)
    (q : code w = [true,true,true,true,true,false] ∧
      code f = [true,true,true,true,true,true]) : Window panel 2 3 w f := by
  simp only [code,List.cons.injEq,and_true] at q
  have j : w 2 3 = f 2 3 := q.1.1.trans q.2.1.symm
  have g : w 2 0 = f 2 0 :=
    (sw 2 0).trans ((q.1.2.1.trans q.2.2.1.symm).trans (sf 0 2))
  have h : w 2 1 = f 2 1 :=
    (sw 2 1).trans ((q.1.2.2.2.1.trans q.2.2.2.2.1.symm).trans (sf 1 2))
  have k : w 3 0 = f 3 0 :=
    (sw 3 0).trans ((q.1.2.2.1.trans q.2.2.2.1.symm).trans (sf 0 3))
  have l : w 3 1 = f 3 1 :=
    (sw 3 1).trans ((q.1.2.2.2.2.1.trans q.2.2.2.2.2.1.symm).trans (sf 1 3))
  have p : w 3 2 = f 3 2 := (sw 3 2).trans (j.trans (sf 2 3))
  simp [Window,panel,readPair,j,g,h,k,l,p]

theorem agree : Window panel 2 3 movieL movieR :=
  window_of_code (symm_light zero panel left) (symm_light zero panel right) observations

theorem not_two : ¬ TwoRows panel movieR := by
  have q := observations
  simp only [code,List.cons.injEq,and_true] at q
  have v : readPair movieL 2 3 = true := by
    rw [readPair,ite_eq_right (by decide : (2:Nat) ≠ 3)]; exact q.1.1
  apply extension_forbidden (w := movieL) (a := 2) (b := 3) (x := 0) (y := 1)
    left_two (by decide) (by decide) v agree (by decide) (by decide)
  simp only [readPair,show (0:Nat) ≠ 1 from by decide,↓reduceIte]
  rw [q.1.2.2.2.2.2,q.2.2.2.2.2.2]
  decide

theorem no_order {ms : List (Move Nat)} {s : List Nat} (t : (ms.map disk).Perm zero)
    (u : s.Perm panel) (cmp : Nat → Nat → Bool) :
    contract cmp s ms right = none := excluded (ls := right) t u rfl not_two

end Xinghan.Marked.Exchange.Sixteen
