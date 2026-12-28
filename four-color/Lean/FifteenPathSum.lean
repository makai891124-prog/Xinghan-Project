import FifteenEchoDistance

/-!
全体二元词上的平移不改总数。如果已有记录不变，新问题却翻转，留下的一边恰好占原来的一半。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

/-- Pull a common factor through counting all binary words. -/
theorem factor (u : Spent n) (c : Nat) :
    amount n (fun w => u w*c) = amount n u*c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [amount,ih,ih,amount,Nat.add_mul]

theorem mono {u v : Spent n} (h : ∀ w, u w ≤ v w) :
    amount n u ≤ amount n v := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [amount,amount]
    exact Nat.add_le_add (ih (fun _ => h _)) (ih (fun _ => h _))

theorem included {u : Spent n} (w : Word n) : u w ≤ amount n u := by
  induction n with
  | zero =>
    have k : w=(fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    rw [k]; exact Nat.le_refl _
  | succ n ih =>
    let v : Word n := fun i => w i.succ
    have k : w=cons (w 0) v := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    rw [k,amount]
    cases w 0
    · exact Nat.le_trans (ih (u:=fun x => u (cons false x)) v) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih (u:=fun x => u (cons true x)) v) (Nat.le_add_left _ _)

theorem translate (u : Spent n) (w : Word n) :
    amount n (fun x => u (diff w x)) = amount n u := by
  induction n with
  | zero =>
    congr 1
    exact funext fun x => congrArg u (funext fun i => Fin.elim0 i)
  | succ n ih =>
    let v : Word n := fun i => w i.succ
    have k (b : Bool) (x : Word n) :
        diff w (cons b x)=cons (w 0 ^^ b) (diff v x) := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    have p (b : Bool) : amount n (fun x => u (diff w (cons b x))) =
        amount n (fun x => u (cons (w 0 ^^ b) x)) := by
      simp only [k]
      exact ih (fun x => u (cons (w 0 ^^ b) x)) v
    rw [amount,p,p,amount]
    cases w 0
    · rfl
    exact Nat.add_comm _ _

def take (u : Spent n) (q : Link) : Spent n :=
  fun w => if ask w q then 0 else u w

theorem bisect {u : Spent n} {v : Word n} {q : Link}
    (same : ∀ w, u (diff v w) = u w) (flip : ask v q=true) :
    amount n (take u q)*2=amount n u := by
  have p : u=(fun w => take u q w + take u q (diff v w)) := by
    funext w
    simp only [take,same,two_links,flip]
    cases ask w q <;> simp
  have r := congrArg (amount n) p
  rw [sum_add,translate,Nat.add_comm,←Nat.mul_two] at r
  exact r.symm

end Xinghan.Marked.Contact.Span.Echo.Local
