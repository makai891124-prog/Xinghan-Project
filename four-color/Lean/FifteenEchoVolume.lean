import FifteenEchoGate

/-!
任意长度的一次错报。每个未花错误的候选词还会占据 t+1 个后续答卷，已花一个的占一个。计数在决策树的两个分支上精确相加。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {n : Nat}
abbrev Spent (n : Nat) := Word n → Nat

def step (c : Spent n) (q : Link) (u : Bool) : Spent n := fun w =>
  c w + if ask w q=u then 0 else 1

inductive Solves : Nat → Spent n → Prop where
  | done {t c} (h : ∀ x y, c x ≤ 1 → c y ≤ 1 → x=y) : Solves t c
  | query {t c} (q : Link) (h : ∀ u, Solves t (step c q u)) : Solves (t+1) c

def possible (n t : Nat) := Solves (n:=n) t (fun _ => 0)

def cons (b : Bool) (w : Word n) : Word (n+1) :=
  fun i => Fin.cases b w i

theorem cons_zero (b : Bool) (w : Word n) : cons b w 0=b := rfl

theorem cons_inj (b : Bool) {u v : Word n} (h : cons b u = cons b v) : u=v := by
  funext i
  exact congrFun h i.succ

def amount : (n : Nat) → Spent n → Nat
  | 0,c => c (fun i => Fin.elim0 i)
  | n+1,c => amount n (fun w => c (cons false w)) + amount n (fun w => c (cons true w))

theorem sum_add (u v : Spent n) :
    amount n (fun w => u w + v w) = amount n u + amount n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [amount]
    have a := ih (fun w => u (cons false w)) (fun w => v (cons false w))
    have b := ih (fun w => u (cons true w)) (fun w => v (cons true w))
    omega

theorem uniform (n k : Nat) : amount n (fun _ => k) = 2^n*k := by
  induction n with
  | zero => simp [amount]
  | succ n ih => rw [amount,ih,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]

theorem empty_sum {u : Spent n} (h : ∀ x, u x=0) : amount n u=0 := by
  rw [show u=(fun _ => 0) from funext h,uniform,Nat.mul_zero]

theorem one_sum {u : Spent n} {k}
    (max : ∀ x, u x≤k) (h : ∀ x y, u x>0 → u y>0 → x=y) :
    amount n u ≤ k := by
  induction n with
  | zero => exact max _
  | succ n ih =>
    have one (b : Bool) : amount n (fun w => u (cons b w)) ≤ k :=
      ih (fun _ => max _) (fun _ _ a p => cons_inj b (h _ _ a p))
    rw [amount]
    by_cases q : ∀ w, u (cons false w)=0
    · rw [empty_sum (u:=fun w => u (cons false w)) q,Nat.zero_add];exact one true
    have z : ∀ w, u (cons true w)=0 := by
      intro w
      apply Nat.eq_zero_of_not_pos
      intro p
      apply q
      intro x
      apply Nat.eq_zero_of_not_pos
      intro a
      have bad : false=true := congrFun (h _ _ a p) 0
      contradiction
    rw [empty_sum (u:=fun w => u (cons true w)) z,Nat.add_zero]
    exact one false

def left (t d : Nat) := if d=0 then t+1 else if d=1 then 1 else 0

theorem two_halves (t d : Nat) (a : Bool) :
    left (t+1) d = left t (d + if a=false then 0 else 1) +
      left t (d + if a=true then 0 else 1) := by
  cases a <;> simp [left] <;> split <;> first | omega | (split <;> omega)

theorem pow_enough (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [Nat.pow_succ];omega

theorem weight_limit {t : Nat} {c : Spent n} (h : Solves t c) :
    amount n (fun w => left t (c w)) ≤ 2^t := by
  induction h with
  | @done t c good =>
    apply Nat.le_trans _ (pow_enough t)
    apply one_sum
    · intro w; unfold left; split <;> first | omega | (split <;> omega)
    have ok {d} (p : left t d>0) : d≤1 := by
      unfold left at p;split at p <;> first | omega | (split at p <;> omega)
    exact fun x y a b => good x y (ok a) (ok b)
  | @query t c q _ ih =>
    have p : (fun w => left (t+1) (c w)) =
        fun w => left t (step c q false w) + left t (step c q true w) :=
      funext fun w => two_halves _ _ (ask w q)
    rw [p,sum_add,Nat.pow_succ]
    have a := ih false
    have b := ih true
    omega

theorem sphere_bound {t : Nat} (h : possible n t) : 2^n*(t+1)≤2^t := by
  have p := weight_limit h
  simp only [left,↓reduceIte,uniform] at p
  exact p

theorem need_extra {d : Nat} (h : possible n (n+d)) : n+d+1 ≤ 2^d := by
  have p := sphere_bound h
  rw [Nat.pow_add] at p
  exact Nat.le_of_mul_le_mul_left p (by have := pow_enough n; omega)

theorem at_least_n {t : Nat} (h : possible n t) : n≤t := by
  have a := sphere_bound h
  by_cases k : n≤t
  · exact k
  have b : 2^t<2^n := Nat.pow_lt_pow_right (by decide) (by omega)
  have d : 2^n ≤ 2^n*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

end Xinghan.Marked.Contact.Span.Echo
