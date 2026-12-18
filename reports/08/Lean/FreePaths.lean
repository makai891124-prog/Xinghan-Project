import FreeBatch
import HexPhase
import MarkovPaths

/-! Two arbitrary complex multipliers, with stretching included in the probability
used by angular moments. A word of n+1 letters has n Markov transitions. -/
open Fourth Filter Topology Seventh
noncomputable section
namespace Eighth

open Seventh.Path
namespace Branch

def letter (x y : ℂ) (b : Bool) := if b then x else y

def chain (x y : ℂ) : (n : ℕ) → Bool → Tail n → ℂ
  | 0, b, _ => letter x y b
  | n+1, b, u => letter x y b * chain x y n (u 0) (Fin.tail u)

theorem closed (x y : ℂ) {P : ℂ → Prop} (hx : P x) (hy : P y)
    (hm : ∀ a b, P a → P b → P (a*b)) (n : ℕ) (b : Bool) (u : Tail n) :
    P (chain x y n b u) := by
  have h (c : Bool) : P (letter x y c) := by cases c; exact hy; exact hx
  induction n generalizing b with
  | zero => exact h b
  | succ n ih => exact hm _ _ (h b) (ih _ _)

theorem lower (x y : ℂ) (n : ℕ) (b : Bool) (u : Tail n) :
    min ‖x‖ ‖y‖ ^ (n+1) ≤ ‖chain x y n b u‖ := by
  have h (c : Bool) : min ‖x‖ ‖y‖ ≤ ‖letter x y c‖ := by
    cases c
    · exact min_le_right _ _
    · exact min_le_left _ _
  induction n generalizing b with
  | zero => rw [chain,pow_one]; exact h b
  | succ n ih =>
    rw [pow_succ' _ (n+1),chain,norm_mul]
    exact mul_le_mul (h b) (ih _ _) (by positivity) (norm_nonneg _)

def paid (k : ℕ) (z : ℂ) := (‖z‖ : ℂ) * Hex.phase z ^ k

theorem paid_mul (k : ℕ) (x y : ℂ) : paid k (x*y) = paid k x * paid k y := by
  simp only [paid,Hex.phase,norm_mul,Complex.ofReal_mul,← div_mul_div_comm,mul_pow]
  ring

private theorem split {A : Type} [AddCommMonoid A] (n : ℕ) (f : Tail (n+1) → A) :
    ∑ u, f u =
      (∑ u : Tail n, f (Fin.cons true u)) + (∑ u : Tail n, f (Fin.cons false u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

def mean (x y : ℂ) (p q : ℝ) (k n : ℕ) (b : Bool) : ℂ :=
  ∑ u : Tail n, (weight p q n b u : ℂ) * paid k (chain x y n b u)

private theorem mean_step (x y : ℂ) (p q : ℝ) (k n : ℕ) (b : Bool) :
    mean x y p q k (n+1) b =
      paid k (letter x y b) *
        ((transition p q b true : ℂ) * mean x y p q k n true +
         (transition p q b false : ℂ) * mean x y p q k n false) := by
  unfold mean
  rw [split]
  simp only [weight,chain,paid_mul,Fin.cons_zero,Fin.tail_cons,Complex.ofReal_mul]
  rw [mul_add]
  congr 1 <;> simp only [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem mean_walk (x y : ℂ) (p q : ℝ) (k n : ℕ) :
    (mean x y p q k n true, mean x y p q k n false) =
      walk p q (paid k x) (paid k y) n := by
  induction n with
  | zero => simp [mean,weight,walk,chain,letter]
  | succ n ih =>
    rw [walk,← ih,mean_step,mean_step]
    simp [update,transition,letter]

theorem paid_sum (x y : ℂ) (p q : ℝ) (k n : ℕ) :
    (∑ i, (fullWeight p q n (enumerator n i) : ℂ) *
      paid k (chain x y n (enumerator n i).1 (enumerator n i).2)) =
        signal p q (paid k x) (paid k y) n := by
  let f (a : Word n) := (fullWeight p q n a : ℂ) * paid k (chain x y n a.1 a.2)
  change ∑ i, f (enumerator n i) = _
  rw [(enumerator n).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool,signal,
    ← mean_walk x y p q k n]
  simp only [f,fullWeight,Complex.ofReal_mul,mul_assoc,← Finset.mul_sum,mean,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

end Branch

def paths (x y : ℂ) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖)
    (p q : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1) (n : ℕ) : Batch where
  size := Fintype.card (Word n)
  v i := Branch.chain x y n (enumerator n i).1 (enumerator n i).2
  nz i := Branch.closed x y (P := fun z => z ≠ 0)
    (norm_pos_iff.mp (by linarith : 0 < ‖x‖)) (norm_pos_iff.mp (by linarith : 0 < ‖y‖))
    (fun _ _ => mul_ne_zero) _ _ _
  w i := fullWeight p q n (enumerator n i)
  nn i := mul_nonneg (by norm_num) (weight_nn p q hp hP hq hQ _ _ _)
  mass := full_mass p q n

variable (x y : ℂ) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖)
    (p q : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)

theorem paths_preserve {P : ℂ → Prop} (hxP : P x) (hyP : P y)
    (hm : ∀ a b, P a → P b → P (a*b)) (n : ℕ)
    (i : Fin (paths x y hx hy p q hp hP hq hQ n).size) :
    P ((paths x y hx hy p q hp hP hq hQ n).v i) :=
  Branch.closed x y hxP hyP hm n (enumerator n i).1 (enumerator n i).2

theorem paths_lower (n : ℕ) :
    min ‖x‖ ‖y‖ ^ (n+1) ≤ (paths x y hx hy p q hp hP hq hQ n).scale := by
  let b := paths x y hx hy p q hp hP hq hQ n
  have h (i : Fin b.size) : min ‖x‖ ‖y‖ ^ (n+1) ≤ ‖b.v i‖ :=
    Branch.lower x y n (enumerator n i).1 (enumerator n i).2
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (b.nn i))
  rw [← Finset.sum_mul,b.mass,one_mul] at he
  exact he

theorem paths_scale :
    Tendsto (fun n => (paths x y hx hy p q hp hP hq hQ n).scale) atTop atTop :=
  tendsto_atTop_mono (paths_lower x y hx hy p q hp hP hq hQ)
    ((tendsto_pow_atTop_atTop_of_one_lt (lt_min hx hy)).comp (tendsto_add_atTop_nat 1))

theorem paths_mass (n : ℕ) :
    ((paths x y hx hy p q hp hP hq hQ n).scale : ℂ) = signal p q ‖x‖ ‖y‖ n := by
  have h := Branch.paid_sum x y p q 0 n
  simp only [Branch.paid,pow_zero,mul_one] at h
  simp only [Batch.scale,Complex.ofReal_sum,Complex.ofReal_mul]
  exact h

include hx hy hp hP hq hQ in
theorem paths_den_ne (n : ℕ) : signal p q ‖x‖ ‖y‖ n ≠ 0 := by
  rw [← paths_mass x y hx hy p q hp hP hq hQ n]
  exact_mod_cast (paths x y hx hy p q hp hP hq hQ n).scale_pos.ne'

theorem paths_coeff (n k : ℕ) :
    (paths x y hx hy p q hp hP hq hQ n).coeff k =
      signal p q ((‖x‖:ℂ)*Hex.phase x^k) ((‖y‖:ℂ)*Hex.phase y^k) n /
        signal p q ‖x‖ ‖y‖ n := by
  change _ = signal p q (Branch.paid k x) (Branch.paid k y) n / _
  rw [← paths_mass x y hx hy p q hp hP hq hQ, ← Branch.paid_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  let b := paths x y hx hy p q hp hP hq hQ n
  change ((b.w i * ‖b.v i‖ / b.scale : ℝ) : ℂ) * (Hex.phase (b.v i))^k =
    (b.w i : ℂ) * Branch.paid k (b.v i) / (b.scale:ℂ)
  rw [Branch.paid,Complex.ofReal_div,Complex.ofReal_mul]
  ring

end Eighth
