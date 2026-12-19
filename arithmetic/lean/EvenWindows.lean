import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Xinghan.EvenWindows

open Finset

/-- Each edge uses its own fourth axis.  The two private pair
coefficients have no compatibility constraints with other edges. -/
structure Link where
  v : ℝ
  ax : ℝ
  ay : ℝ

def one (x : ℝ) := 1 + x
def two (x y xy : ℝ) := 1 + x + y + xy
def three (x y z xy yz zx : ℝ) := 1 + x + y + z + xy + yz + zx

def arm (x y xy : ℝ) (a : Link) :=
  (one a.v)^2 + (two a.v x a.ax)^2 + (two a.v y a.ay)^2 +
  (three a.v x y a.ax xy a.ay)^2

theorem recover (x y xy : ℝ) (a : Link) :
    one a.v - two a.v x a.ax - two a.v y a.ay +
      three a.v x y a.ax xy a.ay = xy := by
  unfold one two three
  ring

theorem arm_bound (x y xy : ℝ) (a : Link) :
    (xy : ℝ)^2 ≤ 4 * arm x y xy a := by
  let p := one a.v
  let q := two a.v x a.ax
  let r := two a.v y a.ay
  let s := three a.v x y a.ax xy a.ay
  have h : p - q - r + s = xy := recover x y xy a
  change xy^2 ≤ 4 * (p^2 + q^2 + r^2 + s^2)
  rw [← h]
  nlinarith only [sq_nonneg (p+q), sq_nonneg (r+s), sq_nonneg (p-q+r-s)]

def cost (x y z xy yz zx : ℝ) (a b c : Link) :=
  (one x)^2 + (one y)^2 + (one z)^2 + (three x y z xy yz zx)^2 +
  arm x y xy a + arm y z yz b + arm z x zx c

theorem triangle_bound (x y z xy yz zx : ℝ) (a b c : Link) :
    1/4 ≤ cost x y z xy yz zx a b c := by
  have h : one x + one y + one z - three x y z xy yz zx + xy + yz + zx = 2 := by
    unfold one three
    ring
  unfold cost
  nlinarith only [h, arm_bound x y xy a, arm_bound y z yz b, arm_bound z x zx c,
    sq_nonneg (one x - 1/8), sq_nonneg (one y - 1/8), sq_nonneg (one z - 1/8),
    sq_nonneg (three x y z xy yz zx + 1/8),
    sq_nonneg (xy - 1/2), sq_nonneg (yz - 1/2), sq_nonneg (zx - 1/2)]

theorem triangle_sharp :
    let a : Link := ⟨-7/8,5/8,5/8⟩
    cost (-7/8) (-7/8) (-7/8) (1/2) (1/2) (1/2) a a a = 1/4 := by
  norm_num [cost, one, two, three, arm]

theorem odd_bound (x y : ℝ) :
    1/3 ≤ (one x)^2 + (one y)^2 + (two x y 0)^2 := by
  unfold one two
  nlinarith only [sq_nonneg (x+2/3),sq_nonneg (y+2/3),sq_nonneg (x+y+4/3)]

variable {ι κ : Type*}

/-- Samples can overlap. Incidence bounds count multiplicity, including
repeated use of a row inside a sample. -/
theorem aggregate (I : Finset ι) (J : Finset κ) (μ : ι → ℝ)
    (A : ι → κ → ℝ) (f : κ → ℝ) (C L : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ μ i)
    (hcost : ∀ i ∈ I, L ≤ ∑ j ∈ J, A i j * (f j)^2)
    (hcap : ∀ j ∈ J, ∑ i ∈ I, μ i * A i j ≤ C) :
    (∑ i ∈ I, μ i) * L ≤ C * ∑ j ∈ J, (f j)^2 := by
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ I, μ i * ∑ j ∈ J, A i j * (f j)^2 :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hcost i hi) (hp i hi)
    _ = ∑ j ∈ J, (∑ i ∈ I, μ i * A i j) * (f j)^2 := by
      simp_rw [mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hcap j hj) (sq_nonneg _)

/-- The diagonal is separate, so there is no unproved divisor bound at zero. -/
theorem kernel_energy (H : Finset ι) (r k : ι → ℝ) (D R M : ℝ)
    (h0 : 0 ≤ D) (h : D ≤ ∑ i ∈ H, r i * k i)
    (hr : ∑ i ∈ H, (r i)^2 ≤ R) (hk : ∑ i ∈ H, (k i)^2 ≤ M) :
    D^2 ≤ R * M := by
  apply le_trans (pow_le_pow_left₀ h0 h 2)
  have a := sum_mul_sq_le_sq_mul_sq H r k
  exact a.trans (mul_le_mul hr hk (sum_nonneg (fun i _ => sq_nonneg _))
    ((sum_nonneg (fun i _ => sq_nonneg _)).trans hr))

end Xinghan.EvenWindows

#print axioms Xinghan.EvenWindows.recover
#print axioms Xinghan.EvenWindows.arm_bound
#print axioms Xinghan.EvenWindows.triangle_bound
#print axioms Xinghan.EvenWindows.triangle_sharp
#print axioms Xinghan.EvenWindows.odd_bound
#print axioms Xinghan.EvenWindows.aggregate
#print axioms Xinghan.EvenWindows.kernel_energy
