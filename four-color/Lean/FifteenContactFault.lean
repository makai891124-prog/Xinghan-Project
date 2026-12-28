import FifteenContactQuestions

/-!
一次问题只送回真或假。真实封口不变，不限定出错的时刻。这里显式保留每一个候选到当前为止需要付出的错报数。
-/
namespace Xinghan.Marked.Contact.Fault

abbrev Cost := Kind → Nat
abbrev Pool := Kind → Prop
def all : Pool := fun _ => True
def nil : Cost := fun _ => 0
def fee (q : Kind) (b : Bool) (i : Nat) (x : Kind) : Nat :=
  if ask x q = b then 0 else i
def pay (c : Cost) (q : Kind) (b : Bool) (i : Nat := 1) : Cost :=
  fun x => c x + fee q b i x

theorem nocharge (c : Cost) (q : Kind) (b : Bool) : pay c q b 0 = c := by
  funext x
  simp [pay,fee]

/-- A finite decision tree. The same question must be sent to both branches. -/
inductive Win (e : Nat) (p : Pool) : Cost → Nat → Prop where
  | done {c t} (h : ∀ x y, p x → p y → c x ≤ e → c y ≤ e → x=y) : Win e p c t
  | split {c t} (q : Kind) (h : ∀ b, Win e p (pay c q b) t) : Win e p c (t+1)

def robust (e t : Nat) := Win e all nil t

/-- Discarding possibilities, reducing remaining allowances or adding time is safe. -/
theorem restrict {e t p c} (h : Win e p c t) {r s u d}
    (time : t ≤ s)
    (bounds : ∀ x, u x → d x ≤ r → p x ∧ c x+r ≤ d x+e) :
    Win r u d s := by
  induction h generalizing s d with
  | done h =>
    apply Win.done
    intro x y ux uy dx dy
    obtain ⟨px,ex⟩ := bounds x ux dx
    obtain ⟨py,ey⟩ := bounds y uy dy
    exact h x y px py (by omega) (by omega)
  | @split c t q _ ih =>
    cases s with
    | zero => omega
    | succ s =>
      apply Win.split q
      intro b
      apply ih b (by omega)
      intro x ux dx
      simp only [pay] at dx ⊢
      obtain ⟨px,ex⟩ := bounds x ux (by omega)
      exact ⟨px,by omega⟩

def Streak (e t : Nat) (p : Pool) (c : Cost) (q : Kind) (b : Bool) :=
  ∀ i, i ≤ e+1 → Win e p (pay c q b i) (t-i)

def Prior (e t : Nat) (p : Pool) (c : Cost) (q : Kind) (b : Bool) :=
  0 < e → Streak (e-1) (t-2) p c q b

theorem cancel (q : Kind) (x : Kind) (b : Bool) (i : Nat) :
    fee q b (i+1) x + fee q (!b) 1 x = fee q b i x + 1 := by
  cases b <;> cases h : ask x q <;> simp [fee,h]

/-- Keep asking the same question. A contrary report cancels one copy and uses
    exactly one false answer. The earlier prefix can be reused. -/
theorem repeat_side {e t p c q b}
    (room : e+1 ≤ t) (ih : Prior e t p c q b)
    (finish : Win e p (pay c q b (e+1)) (t-(e+1))) :
    ∀ i, 1 ≤ i → i ≤ e+1 → Win e p (pay c q b i) (t-i) := by
  suffices aux : ∀ j i, 1 ≤ i → i+j=e+1 → Win e p (pay c q b i) (t-i) by
    intro i m l
    exact aux (e+1-i) i m (by omega)
  intro j
  induction j with
  | zero =>
    intro i _ a
    rw [show i=e+1 by omega]
    exact finish
  | succ j step =>
    intro i m h
    cases i with
    | zero => omega
    | succ i =>
      rw [show t-(i+1) = (t-(i+2))+1 by omega]
      apply Win.split q
      intro b'
      by_cases eq : b'=b
      · subst b'
        apply restrict (step (i+2) (by omega) (by omega)) (by omega)
        intro x px _
        refine ⟨px,?_⟩
        simp only [pay,fee]
        split <;> omega
      have opp : b' = !b := by cases b <;> cases b' <;> simp_all
      subst b'
      apply restrict (ih (by omega) i (by omega)) (by omega)
      intro x px _
      refine ⟨px,?_⟩
      simp only [pay]
      have a := cancel q x b i
      omega

theorem start {e t p c q b} (room : e+1 ≤ t)
    (ih : Prior e t p c q b)
    (finish : Win e p (pay c q b (e+1)) (t-(e+1)))
    (other : Win e p (pay c q (!b)) (t-1)) : Streak e t p c q b := by
  have h := repeat_side room ih finish
  intro i m
  cases i with
  | succ i => exact h _ (by omega) m
  | zero =>
    rw [nocharge,Nat.sub_zero]
    have s : Win e p c ((t-1)+1) := by
      apply Win.split q
      intro ans
      by_cases a : ans=b
      · subst ans
        exact h 1 (by omega) (by omega)
      have v : ans = !b := by cases ans <;> cases b <;> simp_all
      exact v.symm ▸ other
    rwa [show t-1+1=t by omega] at s

end Xinghan.Marked.Contact.Fault
