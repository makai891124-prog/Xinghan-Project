import FifteenFareGroups

/-!
同组两题的共同熄灭数若至多十六，题目只能相差一位。此时三题符号乘积的总和至少为负三。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

def Adj (a b : State) : Prop :=
  (a.core≠b.core ∧ a.first=b.first ∧ a.second=b.second ∧ a.third=b.third) ∨
  (a.core=b.core ∧ a.first≠b.first ∧ a.second=b.second ∧ a.third=b.third) ∨
  (a.core=b.core ∧ a.first=b.first ∧ a.second≠b.second ∧ a.third=b.third) ∨
  (a.core=b.core ∧ a.first=b.first ∧ a.second=b.second ∧ a.third≠b.third)

def value (a b x : State) := sign (measure a x)*sign (measure b x)
def cov (r : P) (a b : State) := four r (value a b)

theorem pair_bound (r : P) (a b : State) :
    cov r a b = -27 ∧ Adj a b ∨ -3 ≤ cov r a b := by
  unfold cov value
  simp only [add_difference]
  rw [four_prod]
  simp only [two_forms,Adj]
  by_cases u : a.core=b.core <;> by_cases v : a.first=b.first <;>
    by_cases w : a.second=b.second <;> by_cases t : a.third=b.third <;>
    simp [u,v,w,t] <;> decide

theorem pair_min (r : P) (a b : State) : -27≤cov r a b := joint_sum r a b

theorem pair_near (d : count r [p,q]≤16) : Adj (shape p) (shape q) := by
  have f : count r [p,q]=four r (meet (shape p) (shape q)) := by
    unfold meet; simp [count,tests,left,unlit]
  have g : 4*count r [p,q]=83+cov r (shape p) (shape q) := by
    rw [f]; exact overlap ..
  rcases pair_bound r (shape p) (shape q) with h|h
  · exact h.2
  omega

def triple (a b c x : State) := value a b x*sign (measure c x)
def joint (r : P) (a b c : State) := four r (triple a b c)
def column (i j k u : P) := diff i j u*bias k u

theorem triple_prod (r : P) (a b c : State) :
    joint r a b c =
    tri (column a.core b.core c.core)*(tri (column a.first b.first c.first)*
    (tri (column a.second b.second c.second)*tri (column a.third b.third c.third))) := by
  have f (i j k t : Int) : i*j*(k*t)=i*k*(j*t) := by
    rw [Int.mul_assoc,← Int.mul_assoc j,Int.mul_comm j k,Int.mul_assoc,Int.mul_assoc]
  rw [← four_prod]
  apply congrArg (four r)
  funext x
  unfold triple value column
  rw [add_difference,factor]
  rw [f,f (diff a.first _ _),f (diff a.second _ _)]

theorem band (i j k : P) : tri (column i j k)= -1 ∨ tri (column i j k)=3 := by
  cases i <;> cases j <;> cases k <;> decide

theorem repeated (i k : P) : tri (column i i k)= -1 := by
  cases i <;> cases k <;> rfl

theorem tri_min (r : P) (a b c : State) : -27≤joint r a b c := by
  rw [triple_prod]
  rcases band a.core b.core c.core with h|h <;>
    rcases band a.first b.first c.first with i|i <;>
    rcases band a.second b.second c.second with j|j <;>
    rcases band a.third b.third c.third with k|k <;> rw [h,i,j,k] <;> decide

theorem tri_near (r : P) (h : Adj a b) (c : State) : -3≤joint r a b c := by
  rw [triple_prod]
  rcases h with ⟨_,i,j,k⟩|⟨i,_,j,k⟩|⟨i,j,_,k⟩|⟨i,j,k,_⟩ <;>
    rw [i,j,k] <;> simp only [repeated] <;>
    first
    | rcases band a.core b.core c.core with w|w <;> rw [w] <;> decide
    | rcases band a.first b.first c.first with w|w <;> rw [w] <;> decide
    | rcases band a.second b.second c.second with w|w <;> rw [w] <;> decide
    | rcases band a.third b.third c.third with w|w <;> rw [w] <;> decide

end Xinghan.Marked.Listen.Hear.Fee
