import Mathlib
namespace Xinghan.SharedPrefix

set_option maxHeartbeats 1300000

/-- Ordered variables correspond to 03,04,12,13,21,22,31,32,40,41,50,60. -/
theorem seven (a b c d e f g h i j k l : ℝ)
    (h1 : |4*a+b-1| ≤ 1/1000)
    (h2 : |a+3*c+d-1| ≤ 1/1000)
    (h3 : |2*c+2*e+f-1| ≤ 1/1000)
    (h4 : |3*c+6*e+3*f+2*g+h-1| ≤ 1/1000)
    (h5 : |6*e+4*g+i+j-1| ≤ 1/1000)
    (h6 : |5*i+k-1| ≤ 1/1000)
    (h7 : |15*i+6*k+l-1| ≤ 1/1000)
    (ab : a = 0 ∨ b = 0)
    (cd : c = 0 ∨ d = 0)
    (cf : c = 0 ∨ f = 0)
    (ef : e = 0 ∨ f = 0)
    (eg : e = 0 ∨ g = 0)
    (gh : g = 0 ∨ h = 0)
    (ij : i = 0 ∨ j = 0)
    (ik : i = 0 ∨ k = 0)
    (kl : k = 0 ∨ l = 0) : False := by
  rw [abs_le] at h1 h2 h3 h4 h5 h6 h7
  have k0 : k = 0 := by
    by_contra hk
    have i0 := ik.resolve_right hk
    have l0 := kl.resolve_left hk
    linarith only [h6,h7,i0,l0]
  have hi : i ≠ 0 := by
    intro t
    linarith only [h6,k0,t]
  have j0 := ij.resolve_left hi
  by_cases he : e = 0
  · have hg : g ≠ 0 := by
      intro t
      linarith only [h5,h6,he,t,j0,k0]
    have h0 := gh.resolve_left hg
    rcases cf with t|t <;> linarith only [h3,h4,h5,h6,h0,he,j0,k0,t]
  · have g0 := eg.resolve_left he
    have f0 := ef.resolve_left he
    have hc : c ≠ 0 := by
      intro t
      linarith only [h3,h5,h6,t,f0,g0,j0,k0]
    have d0 := cd.resolve_left hc
    rcases ab with t|t <;> linarith only [h1,h2,h3,h5,h6,d0,f0,g0,j0,k0,t]

theorem omit_small (x y : ℝ) (h : |x-y| ≤ 63*(1/10^20)) (k : x = 1) :
    |y-1| ≤ 1/1000 := by
  rw [k,abs_sub_comm] at h
  exact h.trans (by norm_num)

theorem empty_ratio (A J σ : ℝ) (hJ : 0 < J) (h : J - σ*A = 0) (hs : σ^2 = 1) :
    A / J = σ := by
  apply (div_eq_iff hJ.ne').2
  linear_combination -σ * h - A * hs

end Xinghan.SharedPrefix
