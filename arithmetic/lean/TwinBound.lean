import TwinGram
namespace Xinghan.Twin
open Finset

theorem absorb {T R a u Z e b : ℝ}
    (ht : 0 ≤ T) (hu : u < a^2) (hlo : a^2*T ≤ R)
    (hhi : R ≤ u*T+Z+e) (he : e^2 ≤ b*T) (hb : 0 ≤ b) :
    (a^2-u)^2*T ≤ 2*(a^2-u)*Z+b := by
  have hp : 0 < a^2-u := sub_pos.mpr hu
  have hy : 2*(a^2-u)*e ≤ (a^2-u)^2*T + b := by
    rcases ht.eq_or_lt with ht | ht
    · rw [← ht,mul_zero] at he
      have hh : e = 0 := by nlinarith
      simp [← ht,hh,hb]
    · apply le_of_mul_le_mul_right _ ht
      nlinarith only [sq_nonneg ((a^2-u)*T-e),he]
  have h1 : (a^2-u)*T ≤ Z+e := by linarith only [hlo,hhi]
  nlinarith only [hy, mul_le_mul_of_nonneg_left h1 hp.le]

variable {A I D J : Type*}

noncomputable def mass (B : Finset A) (K : A → A → ℝ) :=
    ∑ m ∈ B, ∑ n ∈ B, K m n

noncomputable def interaction (B : Finset A) (K : A → A → ℝ)
    (s : Finset J) (v : A → J → ℝ) :=
    ∑ m ∈ B, ∑ n ∈ B, K m n * dot s (v m) (v n)

/-- Two tests coupled by the square of the first Gram matrix. -/
theorem two_tests (B : Finset A) (d : Finset D) (t : Finset I)
    (s : Finset J) (f : A → D → I → ℝ) (v : A → J → ℝ)
    (z : D × I × I → ℝ) (w : J → ℝ) (L a u Z e b : ℝ)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hu : u < a^2)
    (hz : ∀ m ∈ B, L ≤ dot (d ×ˢ t ×ˢ t) (squareFeatures f m) z)
    (hw : ∀ m ∈ B, a ≤ dot s (v m) w) (hw0 : 0 < dot s w w) (hw1 : dot s w w ≤ 1)
    (hhi : interaction B (kernel d t f) s v ≤ u*mass B (kernel d t f)+Z+e)
    (he : e^2 ≤ b*mass B (kernel d t f)) (hb : 0 ≤ b) :
    (a^2-u)^2*((B.card : ℝ)*L)^2 ≤
      (2*(a^2-u)*Z+b)*dot (d ×ˢ t ×ˢ t) z z := by
  have ht : 0 ≤ mass B (kernel d t f) :=
    sum_nonneg fun m _ => sum_nonneg fun n _ => kernel_nn d t f m n
  have h1 := first_test B d t f z L hL hz
  have h2 := schur_test B (d ×ˢ t ×ˢ t) s (squareFeatures f) v w a ha
    (by intros; rw [kernel_repr]; apply kernel_nn) hw
  simp only [kernel_repr] at h2
  change a^2*mass B (kernel d t f) ≤ interaction B (kernel d t f) s v * dot s w w at h2
  have hl : a^2*mass B (kernel d t f) ≤ interaction B (kernel d t f) s v := by
    by_contra! hr
    by_cases hm : 0 ≤ interaction B (kernel d t f) s v
    · exact hr.not_ge (h2.trans (mul_le_of_le_one_right hm hw1))
    have hn := mul_nonneg (sq_nonneg a) ht
    exact (mul_neg_of_neg_of_pos (lt_of_not_ge hm) hw0).not_ge (hn.trans h2)
  have hd := absorb ht hu hl hhi he hb
  calc
    _ ≤ (a^2-u)^2 * (mass B (kernel d t f) * dot (d ×ˢ t ×ˢ t) z z) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = (a^2-u)^2 * mass B (kernel d t f) * dot (d ×ˢ t ×ˢ t) z z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (dot_nonneg _ _)

end Xinghan.Twin