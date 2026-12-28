import FifteenContactFault

/-!
普通的逐问重复法。每次遇到相反回答，配对删去两次，只扣一个错误机会。
-/
namespace Xinghan.Marked.Contact.Fault

def keep (p : Pool) (q : Kind) (b : Bool) : Pool := fun x => p x ∧ ask x q = b

inductive Clear : Pool → Nat → Prop where
  | done {p t} (h : ∀ x y, p x → p y → x=y) : Clear p t
  | split {p t} (q : Kind) (h : ∀ b, Clear (keep p q b) t) : Clear p (t+1)

def budget (e d : Nat) := (e+1)*d+e

theorem bill (e d : Nat) : budget e (d+1) = budget e d + (e+1) := by
  simp only [budget,Nat.mul_succ]
  omega

theorem cheaper (e d : Nat) : budget e d ≤ budget (e+1) d := by
  simp only [budget,Nat.succ_mul]
  omega

theorem prior {e t p c q b} (r : Nat)
    (h : Streak (e-1) r p c q b) (m : r ≤ t-2) : Prior e t p c q b := by
  intro _ i a
  exact restrict (h i a) (by omega) fun _ px _ => ⟨px, Nat.le_refl _⟩

theorem locked {e t p c q b d}
    (h : Win e (keep p q b) d t)
    (more : ∀ x, d x ≤ c x) :
    Win e p (pay c q b (e+1)) t := by
  apply restrict h (Nat.le_refl _)
  intro x px hx
  simp only [pay,fee] at hx ⊢
  have := more x
  split at hx
  · rename_i u
    exact ⟨⟨px,u⟩,by omega⟩
  omega

/-- A depth-d noiseless plan costs at most (e+1)d+e. A first answer
    already in hand can be used, with no assumption that it was true. -/
theorem root {d p q}
    (below : ∀ b e, Win e (keep p q b) nil (budget e d))
    (e : Nat) (b : Bool) : Streak e (budget e (d+1)) p nil q b := by
  induction e using Nat.strongRecOn generalizing b with
  | ind e ih =>
    have room : e+1 ≤ budget e (d+1) := by rw [bill]; omega
    have prev (a : Bool) : Prior e (budget e (d+1)) p nil q a := by
      intro pos
      apply prior _ (ih (e-1) (by omega) a) _ pos
      cases e with
      | zero => omega
      | succ r =>
        have := cheaper r d
        have b₀ : budget (r+1) d = budget r d + d + 1 := by
          simp only [budget,Nat.succ_mul]
          omega
        simp only [Nat.add_sub_cancel,bill]
        omega
    have last (a : Bool) :
        Win e p (pay nil q a (e+1)) (budget e (d+1)-(e+1)) := by
      rw [bill,Nat.add_sub_cancel]
      exact locked (below a e) fun _ => Nat.le_refl _
    exact start room (prev b) (last b)
      (repeat_side room (prev (!b)) (last (!b)) 1 (by omega) (by omega))

theorem simulate {p d} (h : Clear p d) (e : Nat) : Win e p nil (budget e d) := by
  induction h generalizing e with
  | done h => exact Win.done fun x y px py _ _ => h x y px py
  | split q _ ih =>
    have s := root ih e false 0 (by omega)
    rwa [nocharge,Nat.sub_zero] at s

end Xinghan.Marked.Contact.Fault
