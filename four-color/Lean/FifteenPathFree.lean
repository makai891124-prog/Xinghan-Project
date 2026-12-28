import FifteenPathAccount

/-!
独立一问使未错词恰好减半。提问所在组失去一个自由位，同时增加同样多的待纠错词。别组的比例不变。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {c : Spent n} {i j : Nat} {q : Link}
attribute [local instance] wordEq

def Fresh (c : Spent n) (q : Link) := ∃ w, c w=0 ∧ ask w q=true

theorem split_clean (h : Hist s c) (f : Fresh c q) :
    amount n (clean (step c q false))*2=amount n (clean c) := by
  obtain ⟨v,r,k⟩ := f
  rw [clean_step]
  exact bisect (by intro w; simp [clean,h.shift _ _ r]) k

theorem split_fixed (h : Hist s c) (g : confined s i q) (f : Fresh c q) :
    amount n (fixed s (step c q false) i)*2=amount n (fixed s c i) := by
  obtain ⟨v,r,k⟩ := f
  let a := keep s i v
  have d : c a=0 := by unfold a;have := h.part i v;omega
  have z : mute s i a=zero n := by
    funext b;unfold mute a keep zero;split <;> rfl
  rw [fixed_step]
  apply bisect (v:=a) _ ((g v).symm.trans k)
  intro w
  have id : diff (zero n) (mute s i w)=mute s i w := by funext b;simp [diff,zero]
  simp only [fixed,alone,h.shift _ _ d,mute_diff,z,id]

theorem stable_fixed (g : confined s i q) (z : i≠j) (c : Spent n) :
    fixed s (step c q false) j=fixed s c j := by
  funext w
  by_cases a : mute s j w=zero n
  · have k := muted g j w
    rw [a,ask_blank,ite_eq_right z] at k
    simp [fixed,step,← k]
  simp [fixed,alone,a]

theorem split_old (h : Hist s c) (f : Fresh c q) (j : Nat) :
    amount n (take (spent s c j) q)*2=amount n (spent s c j) := by
  obtain ⟨v,r,k⟩ := f
  have d : c (mute s j v)=0 := by have := h.part j v;omega
  exact bisect (by intro w;simp [spent,h.shift _ _ r,mute_diff,h.shift _ _ d]) k

theorem split_paid (h : Hist s c) (g : confined s i q) (f : Fresh c q) (j : Nat) :
    amount n (spent s (step c q false) j)*2 =
      amount n (spent s c j) + if i=j then amount n (clean c) else 0 := by
  by_cases u : i=j
  · subst j
    let extra : Spent n := fun w => if ask w q=true then clean c w else 0
    have a : spent s (step c q false) i =
        (fun w => take (spent s c i) q w + extra w) := by
      funext w;simp [spent_step g h,extra]
    have b : clean c = (fun w => clean (step c q false) w + extra w) := by
      funext w;rw [clean_step];cases k : ask w q <;> simp [extra,take,k]
    have d := congrArg (amount n) b
    rw [sum_add] at d
    rw [a,sum_add,Nat.add_mul,split_old h f,ite_eq_left rfl]
    have e := split_clean h f
    omega
  have a : spent s (step c q false) j=take (spent s c j) q := by
    funext w;simp [spent_step g h,u]
  rw [a,split_old h f,ite_eq_right u,Nat.add_zero]

end Xinghan.Marked.Contact.Span.Echo.Local
