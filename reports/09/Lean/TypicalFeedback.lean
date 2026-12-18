import LatticeLimit

/-! The symmetric Markov chain has one previous raw sign and n transitions.
The predictor chooses the more likely sign (stay on a tie); only prediction
errors are assigned the x multiplier. There is no fair first *error*. -/
open Seventh.Path Seventh.Hex Eighth Eighth.Branch Filter Topology Fourth
noncomputable section
namespace Ninth.Typical

def guess (p : ℝ) (b : Bool) : Bool := if 1-p ≤ p then b else !b

def useX (p : ℝ) (b c : Bool) : Bool := !(guess p b == c)

def switched (p : ℝ) (x y : ℂ) : (n : ℕ) → Bool → Tail n → ℂ
  | 0, _, _ => 1
  | n+1, b, u => Branch.letter x y (useX p b (u 0)) * switched p x y n (u 0) (Fin.tail u)

def err (p : ℝ) := min p (1-p)

def tilted (p : ℝ) (x y : ℂ) := (err p:ℂ)*x + (1-(err p:ℂ))*y

theorem tilted_row (p : ℝ) (x y : ℂ) (b : Bool) :
    (transition p p b true:ℂ)*Branch.letter x y (useX p b true) +
    (transition p p b false:ℂ)*Branch.letter x y (useX p b false) = tilted p x y := by
  by_cases h : 1-p ≤ p
  · cases b <;> simp [tilted,transition,useX,guess,Branch.letter,h,err]; ring
  · cases b <;> simp [tilted,transition,useX,guess,Branch.letter,h,err,min_eq_left (le_of_not_ge h)]; ring

theorem switch_closed (p : ℝ) (x y : ℂ) {P : ℂ → Prop} (one : P 1) (hx : P x) (hy : P y)
    (hm : ∀ a b, P a → P b → P (a*b)) (n : ℕ) (b : Bool) (u : Tail n) :
    P (switched p x y n b u) := by
  have h (c : Bool) : P (Branch.letter x y c) := by cases c; exact hy; exact hx
  induction n generalizing b with
  | zero => exact one
  | succ n ih => exact hm _ _ (h _) (ih _ _)

theorem switched_paid (p : ℝ) (x y : ℂ) (k n : ℕ) (b : Bool) (u : Tail n) :
    paid k (switched p x y n b u) = switched p (paid k x) (paid k y) n b u := by
  have h (c : Bool) : paid k (Branch.letter x y c) = Branch.letter (paid k x) (paid k y) c := by
    cases c <;> rfl
  induction n generalizing b with
  | zero => simp [paid,phase,switched]
  | succ n ih => rw [switched,paid_mul,ih,h,switched]

private theorem split (n : ℕ) (f : Tail (n+1) → ℂ) :
    ∑ u, f u =
      (∑ u : Tail n, f (Fin.cons true u)) + (∑ u : Tail n, f (Fin.cons false u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem switched_mean (p : ℝ) (x y : ℂ) (n : ℕ) (b : Bool) :
    ∑ u, (weight p p n b u : ℂ) * switched p x y n b u = tilted p x y ^ n := by
  induction n generalizing b with
  | zero => simp [weight,switched]
  | succ n ih =>
    rw [split]
    simp only [weight,switched,Fin.cons_zero,Fin.tail_cons,Complex.ofReal_mul]
    rw [pow_succ']
    conv_rhs => lhs; rw [← tilted_row p x y b]
    conv_rhs => rw [add_mul]
    conv_rhs => lhs; rw [← ih true]
    conv_rhs => rhs; rw [← ih false]
    congr 1 <;> simp only [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem switched_sum (p : ℝ) (x y : ℂ) (k n : ℕ) :
    (∑ i, (fullWeight p p n (enumerator n i) : ℂ) *
      paid k (switched p x y n (enumerator n i).1 (enumerator n i).2)) =
        tilted p (paid k x) (paid k y)^n := by
  let f (a : Word n) := (fullWeight p p n a : ℂ) * paid k (switched p x y n a.1 a.2)
  change ∑ i, f (enumerator n i) = _
  rw [(enumerator n).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [f,fullWeight,Complex.ofReal_mul,mul_assoc,← Finset.mul_sum,switched_paid,
    switched_mean,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

def feedback (p : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1)
    (x y : ℂ) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖) (n : ℕ) : Batch where
  size := Fintype.card (Word n)
  v i := switched p x y n (enumerator n i).1 (enumerator n i).2
  nz i := switch_closed p x y (P := fun z => z ≠ 0) one_ne_zero
    (norm_pos_iff.mp (zero_lt_one.trans hx)) (norm_pos_iff.mp (zero_lt_one.trans hy))
    (fun _ _ => mul_ne_zero) _ _ _
  w i := fullWeight p p n (enumerator n i)
  nn i := mul_nonneg (by norm_num) (weight_nn p p hp hP hp hP _ _ _)
  mass := full_mass p p n

variable (p : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1)
    (x y : ℂ) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖)

def gain (p : ℝ) (x y : ℂ) := err p * ‖x‖ + (1-err p)*‖y‖

theorem feedback_scale (n : ℕ) :
    (feedback p hp hP x y hx hy n).scale = gain p x y ^ n := by
  have e := switched_sum p x y 0 n
  simp only [paid,pow_zero,mul_one] at e
  apply Complex.ofReal_injective
  simp only [Batch.scale,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,gain,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
  exact e

theorem feedback_coeff (n k : ℕ) :
    (feedback p hp hP x y hx hy n).coeff k =
      (tilted p (paid k x) (paid k y) / (gain p x y:ℂ)) ^ n := by
  rw [div_pow, ← Complex.ofReal_pow, ← feedback_scale p hp hP x y hx hy n,
    ← switched_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  let b := feedback p hp hP x y hx hy n
  change ((b.w i * ‖b.v i‖ / b.scale : ℝ) : ℂ) * (phase (b.v i))^k =
    (b.w i : ℂ) * paid k (b.v i) / (b.scale:ℂ)
  rw [paid,Complex.ofReal_div,Complex.ofReal_mul]
  ring

theorem feedback_fits {A : Chart} (kx : Keeps A x) (ky : Keeps A y) :
    Fits A (feedback p hp hP x y hx hy) := by
  have one : Keeps A 1 := by
    intro z
    rw [one_mul]
    change Grid (A.symm (A (embed z)))
    rw [A.symm_apply_apply]
    exact emb_grd z
  intro n i
  exact switch_closed p x y one kx ky (fun _ _ => keeps_mul A) n (enumerator n i).1
    (enumerator n i).2

end Ninth.Typical
