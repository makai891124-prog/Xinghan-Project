import FifteenPathSum

/-!
把开关按可比较的范围分成任意多组。一个问题只能碰一组。固定其余组以后，这一组仍保留所有二元词。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

abbrev Blocks (n : Nat) := Fin n → Nat

def keep (s : Blocks n) (j : Nat) (w : Word n) : Word n :=
  fun i => if s i=j then w i else false

def mute (s : Blocks n) (j : Nat) (w : Word n) : Word n :=
  fun i => if s i=j then false else w i

def confined (s : Blocks n) (j : Nat) (q : Link) :=
  ∀ w, ask w q=ask (keep s j w) q

theorem ask_blank (q : Link) : ask (zero n) q=false := by
  have k (i) : wire (zero n) i=false := by unfold wire zero; split <;> rfl
  simp [ask,k]

theorem muted {s : Blocks n} {i} {q} (h : confined s i q) (j) (w : Word n) :
    ask (mute s j w) q=if i=j then false else ask w q := by
  rw [h (mute s j w)]
  by_cases z : i=j
  · subst j
    have p : keep s i (mute s i w)=zero n := by
      funext a;unfold keep mute zero;split <;> rfl
    simp [p,ask_blank]
  have p : keep s i (mute s j w)=keep s i w := by
    funext a;unfold keep mute;split
    · rename_i e;rw [e,ite_eq_right z]
    rfl
  rw [p,ite_eq_right z,h w]

theorem kept {s : Blocks n} {i} {q} (h : confined s i q) (j) (w : Word n) :
    ask (keep s j w) q=if i=j then ask w q else false := by
  rw [h (keep s j w)]
  by_cases z : i=j
  · subst j
    have p : keep s i (keep s i w)=keep s i w := by
      funext a;unfold keep;split <;> rfl
    rw [p,ite_eq_left rfl,h w]
  have p : keep s i (keep s j w)=zero n := by
    funext a;unfold keep zero;split
    · rename_i e;rw [e,ite_eq_right z]
    rfl
  rw [p,ite_eq_right z,ask_blank]

theorem mute_diff (s : Blocks n) (j) (v w : Word n) :
    mute s j (diff v w) = diff (mute s j v) (mute s j w) := by
  funext a;simp only [mute,diff];split <;> rfl

def tail (s : Blocks (n+1)) : Blocks n := fun i => s i.succ

def size : {n : Nat} → Blocks n → Nat → Nat
  | 0, _, _ => 0
  | _+1, s, j => size (tail s) j + if s 0=j then 1 else 0

local instance wordEq (u v : Word n) : Decidable (u=v) :=
  decidable_of_iff (∀ i, u i=v i) ⟨funext,congrFun⟩

def alone (s : Blocks n) (j : Nat) : Spent n :=
  fun w => if mute s j w = zero n then 1 else 0

theorem isolated (s : Blocks n) (j : Nat) :
    amount n (alone s j)=2^size s j := by
  induction n with
  | zero =>
    have e : ∀ w : Word 0, mute s j w=zero 0 := fun _ => funext fun i => Fin.elim0 i
    simp [amount,alone,e,size]
  | succ n ih =>
    have p (b : Bool) (w : Word n) : mute s j (cons b w)=zero (n+1) ↔
        (s 0≠j → b=false) ∧ mute (tail s) j w=zero n := by
      constructor
      · intro u
        have e := congrFun u 0
        exact ⟨by simpa [mute,zero,cons_zero] using e,funext fun i => congrFun u i.succ⟩
      rintro ⟨g,k⟩
      funext i
      refine Fin.cases ?_ (fun a => congrFun k a) i
      simpa [mute,zero,cons_zero] using g
    have a : (fun w => alone s j (cons false w))=alone (tail s) j := by
      funext w;simp [alone,p]
    rw [amount,a,ih,size]
    by_cases z : s 0=j
    · have b : (fun w => alone s j (cons true w))=alone (tail s) j := by
        funext w;simp [alone,p,z]
      rw [b,ih,ite_eq_left z,Nat.pow_succ,Nat.mul_two]
    have b : ∀ w, alone s j (cons true w)=0 := by intro w;simp [alone,p,z]
    rw [empty_sum b,ite_eq_right z,Nat.add_zero,Nat.add_zero]

end Xinghan.Marked.Contact.Span.Echo.Local
