import Mathlib
namespace Xinghan.QueryPrice

variable {G X I : Type*} [AddCommGroup G]
variable (v : I → G) (c : I → ℝ) (χ : G → X → ℝ)

/-- A finite list of reusable parity questions with total price at most b. -/
inductive Fits : ℝ → G → Prop
  | done {b} (hb : 0 ≤ b) : Fits b 0
  | take {b t} (i : I) (h : Fits (b - c i) t) : Fits b (t + v i)

/-- A binary tree. Both children have the same remaining budget. -/
inductive Tree : ℝ → (X → ℝ) → Prop
  | leaf {b} (hb : 0 ≤ b) (a : ℝ) : Tree b (fun _ => a)
  | ask {b f g} (i : I) (yes : Tree (b - c i) f) (no : Tree (b - c i) g) :
      Tree b (fun x => (f x + g x + χ (v i) x * (f x - g x))/2)

variable {v c χ}
omit [AddCommGroup G] in
theorem negate {b f} (h : Tree v c χ b f) : Tree v c χ b (-f) := by
  induction h with
  | leaf hb a => exact Tree.leaf hb (-a)
  | ask i _ _ ih ig =>
    convert Tree.ask i ih ig using 1
    ext x
    simp only [Pi.neg_apply]
    ring

theorem attain (one : ∀ x, χ 0 x = 1) (prod : ∀ s t x, χ (s+t) x = χ s x * χ t x)
    {b t} (h : Fits v c b t) : Tree v c χ b (χ t) := by
  induction h with
  | done hb =>
    rw [show χ 0 = (fun _ => (1 : ℝ)) from funext one]
    exact Tree.leaf hb 1
  | @take b t i _ ih =>
    convert Tree.ask (b := b) i ih (negate ih) using 1
    ext x
    rw [prod,Pi.neg_apply]
    ring

theorem expand {b d t} (h : Fits v c b t) (le : b ≤ d) : Fits v c d t := by
  induction h generalizing d with
  | done hb => exact .done (hb.trans le)
  | take i _ ih => exact .take i (ih (sub_le_sub le (le_refl _)))

theorem shift (M : (X → ℝ) →ₗ[ℝ] ℝ) (prices : ∀ i, 0 ≤ c i) (prod : ∀ s t x, χ (s+t) x = χ s x * χ t x)
    {b f} (h : Tree v c χ b f) (t : G)
    (hz : ∀ u, Fits v c b u → M (χ (t+u)) = 0) :
    M (χ t * f) = 0 := by
  induction h generalizing t with
  | leaf hb a =>
    have he : χ t * (fun _ => a) = a • χ t := by ext x; simp [mul_comm]
    rw [he, map_smul, show M (χ t) = 0 by simpa using hz 0 (.done hb), smul_zero]
  | @ask b f g i hf hg ih ig =>
    have h0 : ∀ u, Fits v c (b - c i) u → M (χ (t+u)) = 0 :=
      fun u hu => hz u (expand hu (sub_le_self _ (prices i)))
    have h1 : ∀ u, Fits v c (b - c i) u → M (χ (t+v i+u)) = 0 := by
      intro u hu
      rw [show t+v i+u=t+(u+v i) by ac_rfl]
      exact hz _ (.take i hu)
    have he : χ t * (fun x => (f x + g x + χ (v i) x * (f x - g x))/2) =
        (1/2 : ℝ) • (χ t * f + χ t * g + (χ (t+v i) * f - χ (t+v i) * g)) := by
      ext x
      simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, prod]
      ring
    rw [he,map_smul,map_add,map_add,map_sub,ih _ h0,ig _ h0,ih _ h1,ig _ h1]
    simp

theorem exact_price (prices : ∀ i, 0 ≤ c i)
    (one : ∀ x, χ 0 x = 1) (prod : ∀ s t x, χ (s+t) x = χ s x * χ t x)
    (M : (X → ℝ) →ₗ[ℝ] ℝ)
    (orth : ∀ u t, u ≠ t → M (χ t * χ u) = 0) (unit : ∀ t, M (χ t * χ t) ≠ 0)
    (t : G) (b : ℝ) : Tree v c χ b (χ t) ↔ Fits v c b t := by
  refine ⟨fun h => ?_, attain one prod⟩
  by_contra hn
  apply unit t
  apply shift M prices prod h t
  intro u hu
  rw [show χ (t+u) = χ t * χ u by ext x; exact prod t u x]
  exact orth u t (fun he => hn (he ▸ hu))

theorem join {b d s t} (h : Fits v c b s) (k : Fits v c d t) :
    Fits v c (b+d) (s+t) := by
  induction k with
  | done hd =>
    rw [add_zero]
    exact expand h (le_add_of_nonneg_right hd)
  | @take a u i _ ih =>
    rw [← add_assoc]
    apply Fits.take
    rw [add_sub_assoc]
    exact ih
end Xinghan.QueryPrice
