import FifteenContactHearing

namespace Xinghan.Marked.Contact.Fault

theorem sum_le {f g : Kind → Nat} (h : ∀ x, f x ≤ g x) : sum f ≤ sum g := by
  unfold sum
  repeat' first | apply Nat.add_le_add | apply h

theorem linear (i j : Nat) (f g : Kind → Nat) :
    sum (fun x => f x*i+g x*j) = sum f * i + sum g * j := by
  simp only [sum,Nat.add_mul]
  omega

end Xinghan.Marked.Contact.Fault
