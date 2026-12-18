import EdgeExpect

/-! Section 24. The index n below counts transitions, hence a word has n+1 signs.
The finite sum uses the true cardinality of each composition's image quotient.
A positive left eigenvector bounds the mean without diagonalization. -/

open Filter Topology Seventh.Path Seventh.Turn Sixth.Response Fourth
open Eighth.Reserve Eighth.Choice
noncomputable section
namespace Ninth.Risk

def moment (U V : Op) (p t : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Word n, fullWeight p p n w * (count (compose U V n w.1 w.2) : ℝ)^t

private theorem raise_cost (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n : ℕ) (c : Bool) (u : Tail n) :
    0 ≤ cost a b n c u ∧ (cost a b n c u)^t = cost (a^t) (b^t) n c u := by
  have h : 0 ≤ one a b c := by cases c <;> simp [one,ha,hb]
  have e : (one a b c)^t = one (a^t) (b^t) c := by cases c <;> rfl
  induction n generalizing c with
  | zero => exact ⟨h,e⟩
  | succ n ih =>
    have hc : 0 ≤ one a b (u 0) := by cases u 0 <;> simp [one,ha,hb]
    have ec : (one a b (u 0))^t = one (a^t) (b^t) (u 0) := by cases u 0 <;> rfl
    obtain ⟨hy,ey⟩ := ih _ _ hc ec
    rw [cost,cost,Real.mul_rpow h hy,ey,e]
    exact ⟨mul_nonneg h hy,rfl⟩

theorem moment_eq (U V : Op) (p t : ℝ) (n : ℕ) :
    moment U V p t n = total ((count U:ℝ)^t) ((count V:ℝ)^t) p n := by
  rw [moment,Fintype.sum_prod_type,Fintype.sum_bool,total]
  simp only [fullWeight,← cost_eq_count,
    (raise_cost _ _ t (Nat.cast_nonneg (α := ℝ) (count U)) (Nat.cast_nonneg (count V)) _ _ _).2,
    mul_assoc,← Finset.mul_sum,row]
  ring

def rad (a b p : ℝ) := p^2*(a-b)^2+4*(1-p)^2*a*b
def rate (a b p : ℝ) := (p*(a+b)+Real.sqrt (rad a b p))/2
def growth (A B p t : ℝ) := (rate (A^t) (B^t) p)^(1/t)

variable {a b p t A B : ℝ}

theorem rate_laws (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hP : p < 1) :
    0 < rate a b p ∧ p*a < rate a b p ∧ p*b < rate a b p ∧
      (rate a b p-p*a)*(rate a b p-p*b) = (1-p)^2*a*b := by
  have hs : 0 < 1-p := sub_pos.mpr hP
  have h : 0 < 4*(1-p)^2*a*b := by positivity
  have hh : 0 < rad a b p := by unfold rad; positivity
  have hsq := Real.sq_sqrt hh.le
  have h0 := Real.sqrt_pos.mpr hh
  have h1 : p*(a-b) < Real.sqrt (rad a b p) := by
    by_contra! hx
    have hf := pow_le_pow_left₀ h0.le hx 2
    unfold rad at *
    nlinarith
  have h2 : p*(b-a) < Real.sqrt (rad a b p) := by
    by_contra! hx
    have hf := pow_le_pow_left₀ h0.le hx 2
    unfold rad at *
    nlinarith
  unfold rate
  refine ⟨by positivity,by linarith,by linarith,?_⟩
  unfold rad at *
  linear_combination hsq / 4

private theorem step (a b p : ℝ) (n : ℕ) (c : Bool) :
    row a b p (n+1) c =
      one a b c * (transition p p c true * row a b p n true +
                   transition p p c false * row a b p n false) := by
  have split (f : Tail (n+1) → ℝ) :
      ∑ u, f u = (∑ u : Tail n, f (Fin.cons true u)) +
        (∑ u : Tail n, f (Fin.cons false u)) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
      Fintype.sum_prod_type,Fintype.sum_bool]
    rfl
  unfold row
  rw [split]
  simp only [weight,cost,Fin.cons_zero,Fin.tail_cons]
  rw [mul_add]
  congr 1 <;> simp only [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem bounds (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hP : p < 1) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ n : ℕ, c*rate a b p^(n+1) ≤ total a b p n ∧
      total a b p n ≤ d*rate a b p^(n+1) := by
  obtain ⟨hr,hra,_,he⟩ := rate_laws ha hb hp hP
  let r := rate a b p
  let x := (1-p)*b
  let y := r-p*a
  have hs : 0 < 1-p := sub_pos.mpr hP
  have hx : 0 < x := mul_pos hs hb
  have hy : 0 < y := sub_pos.mpr hra
  have hxy : 0 < x*a+y*b := by positivity
  have inv (n : ℕ) :
      0 ≤ row a b p n true ∧ 0 ≤ row a b p n false ∧
      x*row a b p n true + y*row a b p n false = (x*a+y*b)*r^n := by
    induction n with
    | zero => simp [row,weight,cost,one,ha.le,hb.le]
    | succ n ih =>
      obtain ⟨hu,hv,hw⟩ := ih
      simp only [step,one,transition,ite_true,ite_false,Bool.false_eq_true]
      refine ⟨by positivity,by positivity,?_⟩
      rw [pow_succ,← mul_assoc (x*a+y*b),← hw]
      dsimp only [x,y,r]
      linear_combination -row a b p n false * he
  let l := min x y
  let u := max x y
  have hl : 0 < l := lt_min hx hy
  have hu : 0 < u := hx.trans_le (le_max_left _ _)
  have hr' : 0 < r := hr
  refine ⟨(x*a+y*b)/(2*u*r),(x*a+y*b)/(2*l*r),by positivity,by positivity,fun n => ?_⟩
  obtain ⟨hf,hg,hw⟩ := inv n
  change _ * r^(n+1) ≤ _ ∧ _ ≤ _ * r^(n+1)
  rw [pow_succ,div_mul_eq_mul_div,div_mul_eq_mul_div]
  constructor
  · rw [div_le_iff₀ (by positivity),← mul_assoc (x*a+y*b),← hw,total]
    have h1 := mul_le_mul_of_nonneg_right (show x ≤ u from le_max_left _ _) hf
    have h2 := mul_le_mul_of_nonneg_right (show y ≤ u from le_max_right _ _) hg
    linear_combination r*h1 + r*h2
  · rw [le_div_iff₀ (by positivity),← mul_assoc (x*a+y*b),← hw,total]
    have h1 := mul_le_mul_of_nonneg_right (show l ≤ x from min_le_left _ _) hf
    have h2 := mul_le_mul_of_nonneg_right (show l ≤ y from min_le_right _ _) hg
    linear_combination r*h1 + r*h2


private theorem root_mul_limit {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (c*r^(n+1))^(1/((n:ℝ)+1))) atTop (𝓝 r) := by
  have hc' := (tendsto_const_nhds (x := c)).rpow
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (.inl hc.ne')
  rw [Real.rpow_zero] at hc'
  apply Tendsto.congr' _ (show Tendsto (fun n : ℕ => c^(1/((n:ℝ)+1))*r) atTop (𝓝 r)
    from by simpa using hc'.mul_const r)
  filter_upwards with n
  rw [Real.mul_rpow hc.le (pow_nonneg hr.le _),← Real.rpow_natCast_mul hr.le,Nat.cast_add,
    Nat.cast_one,mul_one_div,div_self (by positivity),Real.rpow_one]

theorem total_limit (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hP : p < 1) :
    Tendsto (fun n : ℕ => (total a b p n)^(1/((n:ℝ)+1))) atTop (𝓝 (rate a b p)) := by
  obtain ⟨c,d,hc,hd,h⟩ := bounds ha hb hp hP
  have hr := (rate_laws ha hb hp hP).1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (root_mul_limit hc hr) (root_mul_limit hd hr)
  · exact fun n => Real.rpow_le_rpow (by positivity) (h n).1 (by positivity)
  · exact fun n => Real.rpow_le_rpow (le_trans (by positivity) (h n).1) (h n).2 (by positivity)

theorem growth_limit (ha : 0 < A) (hb : 0 < B) (hp : 0 ≤ p) (hP : p < 1)
    (ht : 0 < t) :
    Tendsto (fun n : ℕ => ((total (A^t) (B^t) p n)^(1/t))^(1/((n:ℝ)+1)))
      atTop (𝓝 (growth A B p t)) := by
  have h1 := Real.rpow_pos_of_pos ha t
  have h2 := Real.rpow_pos_of_pos hb t
  have h := total_limit h1 h2 hp hP
  obtain ⟨c,d,hc,hd,hb'⟩ := bounds h1 h2 hp hP
  have hr := (rate_laws h1 h2 hp hP).1
  apply Tendsto.congr' _ (h.rpow tendsto_const_nhds (.inr (one_div_pos.mpr ht)))
  filter_upwards with n
  have h0 : 0 ≤ total (A^t) (B^t) p n := le_trans (by positivity) (hb' n).1
  rw [← Real.rpow_mul h0,← Real.rpow_mul h0,mul_comm]

theorem moment_limit {U V : Op} (hu : 0 < count U) (hv : 0 < count V)
    (hp : 0 ≤ p) (hP : p < 1) (ht : 0 < t) :
    Tendsto (fun n : ℕ => ((moment U V p t n)^(1/t))^(1/((n:ℝ)+1)))
      atTop (𝓝 (growth (count U) (count V) p t)) := by
  simp only [moment_eq]
  exact growth_limit (by exact_mod_cast hu) (by exact_mod_cast hv) hp hP ht

end Ninth.Risk

