import Contrast

namespace Xinghan.AxisSwap

def proper (a b c d : ℝ) := (1-a)*(1-b)*(1-c)*(1-d)-a*b*c*d

theorem zero_when_cd (a b c d : ℝ) (ne : (1-a)*(1-b)*(1-c)*(1-d)=0) :
    proper a b c d + (c*d)*(a*b) = 0 := by
  unfold proper
  rw [ne]
  ring

theorem mixed_price (p q r s m N : ℕ)
    (cheap : (m*p*q)^2 ≤ N) (costly : N < (m*r*s)^2) :
    (m*p*q)^2 ≤ N ∧ ¬ (m*r*s)^2 ≤ N := ⟨cheap, not_le.mpr costly⟩

def response (a b c d : ℝ) := 4 - 6*(a+b) + 4*a*b + 6*a*b*(c+d)

theorem miss_cross (a b : ℝ) :
    response a b 1 1 - response a b 1 0 - response a b 0 1 + response a b 0 0 = 0 := by
  unfold response
  ring

theorem new_face (a b c d : ℝ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1)
    (changed : a*b ≠ c*d) :
    - (2-3*a)*(2-3*b)*(2-3*c)*(2-3*d) + (c*d-a*b)*response a b c d = 0 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    norm_num at changed <;> norm_num [response]

end Xinghan.AxisSwap

