import MarkovCore

/-!
A history is a Boolean first sign followed by n further signs. We enumerate
the full joint law, including zero-mass histories, by a finite equivalence.
The individual transition probabilities may be asymmetric.
-/

open Fourth Sixth
open scoped ComplexConjugate
noncomputable section
namespace Seventh

namespace Path

abbrev Tail (n : ℕ) := Fin n → Bool
abbrev Word (n : ℕ) := Bool × Tail n

def transition (p q : ℝ) (b c : Bool) : ℝ :=
  if b then (if c then p else 1-p) else (if c then 1-q else q)

def letter (m : ℕ) (b : Bool) : ℂ :=
  if b then step m else conj (step m)

def product (m : ℕ) : (n : ℕ) → Bool → Tail n → ℂ
  | 0, b, _ => letter m b
  | n+1, b, u => letter m b * product m n (u 0) (Fin.tail u)

def weight (p q : ℝ) : (n : ℕ) → Bool → Tail n → ℝ
  | 0, _, _ => 1
  | n+1, b, u => transition p q b (u 0) * weight p q n (u 0) (Fin.tail u)

private theorem split {A : Type} [AddCommMonoid A] (n : ℕ) (f : Tail (n+1) → A) :
    ∑ u, f u =
      (∑ u : Tail n, f (Fin.cons true u)) + (∑ u : Tail n, f (Fin.cons false u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem product_grid (m n : ℕ) (b : Bool) (u : Tail n) : Grid (product m n b u) := by
  have g (c : Bool) : Grid (letter m c) := by
    cases c
    · exact bar_grid m
    · exact step_grid m
  induction n generalizing b with
  | zero => exact g b
  | succ n ih => exact (g b).mul (ih _ _)

theorem product_norm (m n : ℕ) (b : Bool) (u : Tail n) :
    ‖product m n b u‖ = ‖step m‖^(n+1) := by
  have g (c : Bool) : ‖letter m c‖ = ‖step m‖ := by
    cases c <;> simp [letter]
  induction n generalizing b with
  | zero => simp [product,g]
  | succ n ih => rw [product,norm_mul,g,ih,pow_succ' _ (n+1)]

theorem product_ne (m n : ℕ) (b : Bool) (u : Tail n) : product m n b u ≠ 0 := by
  rw [← norm_ne_zero_iff,product_norm]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Fifth.step_ne m))

theorem weight_nn (p q : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (n : ℕ) (b : Bool) (u : Tail n) : 0 ≤ weight p q n b u := by
  induction n generalizing b with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [weight]
    apply mul_nonneg _ (ih _ _)
    unfold transition
    split_ifs <;> linarith

theorem weight_mass (p q : ℝ) (n : ℕ) (b : Bool) : ∑ u, weight p q n b u = 1 := by
  induction n generalizing b with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ n ih =>
    rw [split]
    simp only [weight,Fin.cons_zero,Fin.tail_cons,← Finset.mul_sum,ih]
    cases b <;> simp [transition]

def rate (m n : ℕ) (b : Bool) (u : Tail n) : ℂ :=
  product m n b u / (‖product m n b u‖ : ℂ)

private theorem letter_rate (m : ℕ) (b : Bool) :
    letter m b / (‖letter m b‖ : ℂ) =
      if b then (Fifth.dir m : ℂ) else (↑((Fifth.dir m)⁻¹) : ℂ) := by
  cases b
  · simp only [letter,Bool.false_eq_true,ite_false,Complex.norm_conj,Circle.coe_inv_eq_conj]
    change _ = conj (step m / (‖step m‖ : ℂ))
    rw [map_div₀,Complex.conj_ofReal]
  · rfl

private theorem rate_step (m n : ℕ) (b : Bool) (u : Tail (n+1)) :
    rate m (n+1) b u =
      (if b then (Fifth.dir m : ℂ) else (↑((Fifth.dir m)⁻¹) : ℂ)) *
        rate m n (u 0) (Fin.tail u) := by
  rw [← letter_rate]
  simp only [rate,product,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

def mean (m : ℕ) (p q : ℝ) (k n : ℕ) (b : Bool) : ℂ :=
  ∑ u : Tail n, (weight p q n b u : ℂ) * rate m n b u ^ k

private theorem mean_step (m : ℕ) (p q : ℝ) (k n : ℕ) (b : Bool) :
    mean m p q k (n+1) b =
      (if b then (Fifth.dir m : ℂ) else (↑((Fifth.dir m)⁻¹) : ℂ))^k *
        ((transition p q b true : ℂ) * mean m p q k n true +
         (transition p q b false : ℂ) * mean m p q k n false) := by
  unfold mean
  rw [split]
  simp only [weight,rate_step,Fin.cons_zero,Fin.tail_cons,Complex.ofReal_mul,mul_pow]
  rw [mul_add]
  congr 1 <;> simp only [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem mean_walk (m : ℕ) (p q : ℝ) (k n : ℕ) :
    (mean m p q k n true, mean m p q k n false) =
      walk p q ((Fifth.dir m : ℂ)^k) ((↑((Fifth.dir m)⁻¹) : ℂ)^k) n := by
  induction n with
  | zero =>
    have he (b : Bool) : rate m 0 b default =
        if b then (Fifth.dir m : ℂ) else (↑((Fifth.dir m)⁻¹) : ℂ) := letter_rate _ _
    simp only [mean,Fintype.sum_unique,weight,walk]
    erw [he true,he false]
    simp
  | succ n ih =>
    rw [walk,← ih,mean_step,mean_step]
    simp [update,transition]

def enumerator (n : ℕ) : Fin (Fintype.card (Word n)) ≃ Word n := (Fintype.equivFin _).symm

def fullWeight (p q : ℝ) (n : ℕ) (a : Word n) : ℝ := (1/2) * weight p q n a.1 a.2

theorem full_mass (p q : ℝ) (n : ℕ) : ∑ i, fullWeight p q n (enumerator n i) = 1 := by
  rw [(enumerator n).sum_comp (fullWeight p q n),Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [fullWeight,← Finset.mul_sum,weight_mass]
  norm_num

end Path

open Seventh.Path

def paths (m : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (n : ℕ) : Batch where
  size := Fintype.card (Word n)
  v i := product m n (enumerator n i).1 (enumerator n i).2
  grid i := product_grid _ _ _ _
  nz i := product_ne _ _ _ _
  w i := fullWeight p q n (enumerator n i)
  nn i := mul_nonneg (by norm_num) (weight_nn p q hp hP hq hQ _ _ _)
  mass := full_mass p q n

variable (m : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)

theorem paths_scale (n : ℕ) :
    (paths m p q hp hP hq hQ n).scale = ‖step m‖^(n+1) := by
  simp only [Batch.scale,paths,product_norm,← Finset.sum_mul]
  erw [full_mass p q n,one_mul]

theorem paths_q (n : ℕ) (i : Fin (paths m p q hp hP hq hQ n).size) :
    (paths m p q hp hP hq hQ n).q i = (paths m p q hp hP hq hQ n).w i := by
  rw [Batch.q,paths_scale]
  simp only [paths,product_norm,mul_div_cancel_right₀ _
    (pow_ne_zero (n+1) (norm_ne_zero_iff.mpr (Fifth.step_ne m)))]

theorem paths_coeff (n k : ℕ) :
    (paths m p q hp hP hq hQ n).coeff k =
      signal p q ((Fifth.dir m : ℂ)^k) ((↑((Fifth.dir m)⁻¹) : ℂ)^k) n := by
  let f (a : Word n) := (fullWeight p q n a : ℂ) * rate m n a.1 a.2 ^ k
  rw [Batch.coeff]
  simp only [paths_q]
  change ∑ i, f (enumerator n i) = _
  rw [(enumerator n).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool,signal,
    ← mean_walk m p q k n]
  simp only [f,fullWeight,Complex.ofReal_mul,mul_assoc,← Finset.mul_sum,mean,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

end Seventh
