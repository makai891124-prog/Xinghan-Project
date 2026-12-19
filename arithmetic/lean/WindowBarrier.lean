import Mathlib

namespace Xinghan.WindowBarrier
set_option maxHeartbeats 1100000

theorem two_point (h : ℝ) :
    (1/3:ℝ)+2/3=1 ∧ 2/3*(3*h/2)=h ∧ 2/3*(3*h/2)^2=3/2*h^2 ∧
    2/3*(3*h/2)^3=9/4*h^3 := by
  constructor
  · norm_num
  exact ⟨by ring, by ring, by ring⟩

theorem cubic (x a b c : ℝ) :
    x^3 - (a+b+c)*x^2 + (a*b+a*c+b*c)*x - a*b*c =
      (x-a)*(x-b)*(x-c) := by ring

noncomputable def mass (s t u a b c : ℝ) : ℝ := (u-(b+c)*t+b*c*s)/((a-b)*(a-c))

theorem recover (s t u v a b c : ℝ) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (h : v-(a+b+c)*u+(a*b+a*c+b*c)*t-a*b*c*s=0) :
    let A := mass s t u a b c
    let B := mass s t u b a c
    let C := mass s t u c a b
    A+B+C=s ∧ A*a+B*b+C*c=t ∧ A*a^2+B*b^2+C*c^2=u ∧ A*a^3+B*b^3+C*c^3=v := by
  have ba := Ne.symm ab
  have ca := Ne.symm ac
  have cb := Ne.symm bc
  dsimp only [mass]
  rw [show v=(a+b+c)*u-(a*b+a*c+b*c)*t+a*b*c*s by linarith]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem transfer (s t u v a b c A B C x y z w : ℝ)
    (h : A+B+C=s ∧ A*a+B*b+C*c=t ∧ A*a^2+B*b^2+C*c^2=u ∧ A*a^3+B*b^3+C*c^3=v)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (f : ℝ → ℝ) (hf : ∀ r, f r=x+y*r+z*r^2+w*r^3)
    (pa : f a ≤ 0) (pb : f b ≤ 0) (pc : f c ≤ 0) :
    x*s+y*t+z*u+w*v ≤ 0 := by
  have e : x*s+y*t+z*u+w*v = A*f a+B*f b+C*f c := by
    rw [← h.1,← h.2.1,← h.2.2.1,← h.2.2.2,hf,hf,hf]
    ring
  rw [e]
  linarith [mul_nonpos_of_nonneg_of_nonpos ha pa,
    mul_nonpos_of_nonneg_of_nonpos hb pb,mul_nonpos_of_nonneg_of_nonpos hc pc]

theorem surplus : (436389057:ℝ)/10^12 - 5*(1/80000) > 37/100000 := by norm_num

theorem next_price (x y z : ℝ) (hx : x < 31/150) (hy : y < 31/150)
    (hz : z ≤ 13/150) : x+y+z < 1/2 := by linarith

end Xinghan.WindowBarrier