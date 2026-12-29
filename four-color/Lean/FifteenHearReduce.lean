import FifteenHearShared

/-!
把末位已知的分支送回之前的平衡引理。哪怕前三组都听不到，四个省点的问题依然足够。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}
variable {z : Bool}

theorem mate_inj (hx : late x) (hy : late y) (e : mate x=mate y) : x=y := by
  have h : x.third=y.third := hx.1.trans hy.1.symm
  cases x; cases y
  simp only [mate,State.mk.injEq] at e
  simp_all only

theorem cheap_reads (a : r=x.total) (b : r=y.total) (hx : late x) (hy : late y)
    (e : see x (cheapFour r)=see y (cheapFour r)) : x=y := by
  rw [cheapFour] at e
  obtain ⟨t,g⟩ := first e
  have m := pivot_balance a hx
  have n := pivot_balance b hy
  rw [← t] at n
  rw [last] at g
  obtain ⟨u,l⟩ := first g
  obtain ⟨w,f⟩ := first l
  have q := equal_spot a b hx hy m.2.1 t u (first f).1
  rw [pivot_notch a hx,pivot_notch b hy] at u w
  have h := bits_suffice m n w u q
  exact mate_inj hx hy (restore (a.symm.trans b) m n h.1 h.2)

def twoFinal : Rule :=
  fork (bar .a .a) fun g => if g then cheapFour .a else cheapFour .b

def threeFinal : Rule :=
  fork (bar .z .a) fun g => if g then cheapFour .z else twoFinal

theorem pair_cheaper (a : P.z≠x.total) (b : P.z≠y.total) (hx : late x) (hy : late y)
    (e : see x twoFinal=see y twoFinal) : x=y := by
  rw [twoFinal] at e
  obtain ⟨u,t⟩ := first e
  rw [indicates hx,indicates hy] at u
  rw [indicates hx] at t
  by_cases h : P.a=x.total
  · have g : P.a=y.total := of_decide_eq_true (u.symm.trans (decide_eq_true h))
    rw [decide_eq_true h] at t
    exact cheap_reads h g hx hy t
  have w : P.a≠y.total := by simp [h] at u; exact u
  have last (i : P) (l : P.z≠i) (r : P.a≠i) : P.b=i := by
    revert l r; cases i <;> decide
  rw [decide_eq_false h] at t
  exact cheap_reads (last _ a h) (last _ b w) hx hy t

theorem known (hx : late x) (hy : late y)
    (e : see x threeFinal=see y threeFinal) : x=y := by
  rw [threeFinal] at e
  obtain ⟨u,t⟩ := first e
  rw [indicates hx,indicates hy] at u
  rw [indicates hx] at t
  by_cases h : P.z=x.total
  · have g : P.z=y.total := of_decide_eq_true (u.symm.trans (decide_eq_true h))
    rw [decide_eq_true h] at t
    exact cheap_reads h g hx hy t
  have w : P.z≠y.total := by simp [h] at u; exact u
  rw [decide_eq_false h] at t
  exact pair_cheaper h w hx hy t

end Xinghan.Marked.Listen.Hear
