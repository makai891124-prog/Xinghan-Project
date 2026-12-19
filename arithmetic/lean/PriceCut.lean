import Mathlib

namespace Xinghan.Shape
set_option autoImplicit false

def excess (A F G U V h m n x y z : ℚ) : ℚ :=
  10 + 2*(U*x+V*y+h*z) + A*x^2+F*y^2+2*G*x*y+h*z^2+2*m*x*z+2*n*y*z

theorem evaluate (k e t : ℕ → ℚ) (I : Finset ℕ) (size : I.card = 12)
    (ht : ∀ i ∈ I, t i ^ 2 = t i) (x y z : ℚ) :
    ∑ i ∈ I, (1+k i*x+e i*y+t i*z)^2 =
    2 + excess (∑ i ∈ I, k i ^ 2) (∑ i ∈ I, e i ^ 2) (∑ i ∈ I, k i * e i)
     (∑ i ∈ I, k i) (∑ i ∈ I, e i) (∑ i ∈ I, t i)
     (∑ i ∈ I, k i*t i) (∑ i ∈ I, e i*t i) x y z := by
  have f (i : ℕ) (hi : i ∈ I) :
      (1+k i*x+e i*y+t i*z)^2 =
      1+k i*(2*x)+e i*(2*y)+t i*(2*z)+k i^2*x^2+e i^2*y^2+
      (k i*e i)*(2*x*y)+t i*z^2+(k i*t i)*(2*x*z)+(e i*t i)*(2*y*z) := by
    linear_combination z^2 * ht i hi
  rw [Finset.sum_congr rfl f]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul,size,excess]
  norm_num
  ring

theorem disc (J w d : ℚ) (h : ∀ z : ℚ, 0 ≤ J + 2*w*z + d*z^2) :
    0 ≤ J ∧ w*w ≤ J*d := by
  have pos : 0 ≤ J := by simpa using h 0
  refine ⟨pos,?_⟩
  have dp : 0 ≤ d := by
    by_contra! neg
    let t := (J+1)/(-d)
    have ht : t * (-d) = J+1 := div_mul_cancel₀ _ (by linarith)
    have a := h (t+1)
    have b := h (-(t+1))
    have c : d*t^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg _)
    linarith
  rcases dp.eq_or_lt with hd|hd
  · subst d
    by_cases g : w = 0
    · simp [g]
    have t := h (-(J+1)/w)
    have s := div_mul_cancel₀ (-(J+1)) g
    linarith
  · have f := mul_nonneg (h (-w/d)) hd.le
    have eq : (-w/d)*d = -w := div_mul_cancel₀ _ hd.ne'
    have p := congrArg (fun a : ℚ => a^2) eq
    have v := congrArg (fun a : ℚ => a*w) eq
    linarith

set_option maxHeartbeats 900000 in
theorem gram_cut (A F G U V h m n : ℚ)
    (pos : 0 < A*F-G*G) (all : ∀ x y z, 0 ≤ excess A F G U V h m n x y z) :
    let D := A*F-G*G
    let X := G*V-F*U
    let Y := G*U-A*V
    let J := 10*D+X*U+Y*V
    let w := h*D+X*m+Y*n
    let d := h*D-(F*m*m-2*G*m*n+A*n*n)
    0 ≤ J ∧ w*w ≤ J*d := by
  intro D X Y J w d
  apply disc
  intro z
  let x := (X+(G*n-F*m)*z)/D
  let y := (Y+(G*m-A*n)*z)/D
  have hp : 0 < D := pos
  have t : (J + 2*w*z + d*z^2)*D = excess A F G U V h m n x y z * D^2 := by
    unfold excess
    dsimp only [x,y,J,d,w]
    field_simp
    dsimp only [D,X,Y]
    ring
  apply nonneg_of_mul_nonneg_left _ hp
  rw [t]
  exact mul_nonneg (all x y z) (sq_nonneg D)

end Xinghan.Shape

