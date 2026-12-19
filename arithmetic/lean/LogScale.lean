import Mathlib

namespace Xinghan

/-- No continuity or differentiability is assumed on this discrete semigroup. -/
structure Tariff (c : ℕ → ℝ) : Prop where
  order : ∀ a b : ℕ, 0 < a → a ≤ b → c a ≤ c b
  serial : ∀ a b : ℕ, 0 < a → 0 < b → c (a*b) = c a + c b
  scale : c 2 = Real.log 2

theorem price_pow (c : ℕ → ℝ) (h : Tariff c) (a n : ℕ) (ha : 0 < a) :
    c (a^n) = n * c a := by
  induction n with
  | zero =>
    have h1 := h.serial 1 1 (by decide) (by decide)
    norm_num at h1 ⊢
    linarith
  | succ n ih =>
    rw [pow_succ,h.serial _ _ (by positivity) ha,ih]
    push_cast
    ring

private theorem squeeze_integer (x y L : ℝ) (hx : 0 ≤ x) (hl : 0 < L)
    (h : ∀ n k : ℕ, (n:ℝ)*x ≤ k*L → (n:ℝ)*y ≤ k*L) : y ≤ x := by
  by_contra! hy
  obtain ⟨n,hn⟩ := exists_nat_gt (L / (y-x))
  have hd := (div_lt_iff₀ (sub_pos.mpr hy)).mp hn
  let k := ⌊(n:ℝ)*x/L⌋₊
  have hu : (n:ℝ)*x < ((k:ℝ)+1)*L := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one _)
  have hd' : (k:ℝ)*L ≤ (n:ℝ)*x := (le_div_iff₀ hl).mp (Nat.floor_le (by positivity))
  have hv := h n (k+1) (by push_cast; exact hu.le)
  push_cast at hv
  linarith

/-- A logarithm is forced by multiplicative replication, order and one
unit of calibration. Reusing Boolean inputs alone does not give seriality. -/
theorem tariff_unique (c : ℕ → ℝ) (h : Tariff c) (a : ℕ) (ha : 0 < a) :
    c a = Real.log a := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : c 1 = 0 := by simpa using price_pow c h 1 0 (by decide)
  have hca : 0 ≤ c a := h0 ▸ h.order 1 a (by decide) ha
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have equiv (n k : ℕ) : a^n ≤ 2^k ↔ (n:ℝ)*Real.log a ≤ k*Real.log 2 := by
    rw [← Real.log_pow,← Real.log_pow,Real.log_le_log_iff (by positivity) (by positivity)]
    norm_cast
  have cmp (n k : ℕ) (e : a^n ≤ 2^k) : (n:ℝ)*c a ≤ k*Real.log 2 := by
    have t := h.order _ _ (by positivity) e
    rw [price_pow c h a n ha,price_pow c h 2 k (by decide),h.scale] at t
    exact t
  refine le_antisymm (squeeze_integer _ _ _ hla hL fun n k e => cmp n k ((equiv n k).mpr e)) ?_
  by_contra! hy
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log 2 / (Real.log a - c a))
  have hd := (div_lt_iff₀ (sub_pos.mpr hy)).mp hn
  let k := ⌊(n:ℝ)*c a/Real.log 2⌋₊ + 1
  have hu : (n:ℝ)*c a < (k:ℝ)*Real.log 2 := by
    unfold k
    push_cast
    exact (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
  have hlo : ((k:ℝ)-1)*Real.log 2 ≤ (n:ℝ)*c a := by
    unfold k
    push_cast
    rw [add_sub_cancel_right]
    exact (le_div_iff₀ hL).mp (Nat.floor_le (by positivity))
  have e : a^n ≤ 2^k := by
    by_contra! hbad
    have t := h.order _ _ (by positivity) hbad.le
    rw [price_pow c h a n ha,price_pow c h 2 k (by decide),h.scale] at t
    exact hu.not_ge t
  linarith [(equiv n k).mp e]

theorem log_tariff : Tariff (fun d => Real.log d) where
  order a b ha hab := Real.log_le_log (by positivity) (by exact_mod_cast hab)
  serial a b ha hb := by rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  scale := by norm_num

theorem gate_calibration (B : Finset ℕ) (N : ℕ) (hn : 0 < N)
    (hb : ∀ p ∈ B, 0 < p) :
    (∏ p ∈ B, p)^2 ≤ N ↔ 2 * (∑ p ∈ B, Real.log p) ≤ Real.log N := by
  have hprod : 0 < ∏ p ∈ B, (p:ℝ) := Finset.prod_pos fun p hp => by exact_mod_cast hb p hp
  have he := Real.log_le_log_iff (show (0:ℝ) < (∏ p ∈ B, (p:ℝ))^2 by positivity)
    (show 0 < (N:ℝ) by positivity)
  rw [Real.log_pow,Real.log_prod (fun p hp => by exact_mod_cast (hb p hp).ne')] at he
  rw [← Nat.cast_prod,← Nat.cast_pow,Nat.cast_le] at he
  simpa only [Nat.cast_ofNat] using he.symm

end Xinghan

namespace Xinghan
noncomputable section

def arc (A : Finset ℕ) (p : ℕ) : ℝ := if p ∈ A then Real.log p else 0
def state (A : Finset ℕ) (p : ℕ) : ℝ := if p ∈ A then Real.sqrt (Real.log p) else 0
def editCost (I A B : Finset ℕ) : ℝ := ∑ p ∈ I, |arc A p - arc B p|

theorem change_triangle (I A B C : Finset ℕ) :
    editCost I A C ≤ editCost I A B + editCost I B C := by
  unfold editCost
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _ => abs_sub_le _ (arc B p) _)

theorem change_comm (I A B : Finset ℕ) : editCost I A B = editCost I B A :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem change_separates (I A B : Finset ℕ) (hi : ∀ p ∈ I, 1 < p) (ha : A ⊆ I) (hb : B ⊆ I) :
    editCost I A B = 0 ↔ A = B := by
  constructor
  · intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := I) (f := fun p => |arc A p - arc B p|) (fun _ _ => abs_nonneg _)).mp he
    ext p
    by_cases h : p ∈ I
    · have e := sub_eq_zero.mp (abs_eq_zero.mp (hz p h))
      have hp := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hi _ h)
      by_cases a : p ∈ A <;> by_cases b : p ∈ B <;>
        simp [arc,a,b,hp.ne',Ne.symm hp.ne'] at e ⊢
    · exact ⟨fun a => (h (ha a)).elim,fun b => (h (hb b)).elim⟩
  · rintro rfl
    simp [editCost]

theorem change_square (I A B : Finset ℕ) (hi : ∀ p ∈ I, 1 < p) :
    editCost I A B = ∑ p ∈ I, (state A p - state B p)^2 := by
  refine Finset.sum_congr rfl fun p hp => ?_
  have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hi _ hp)
  by_cases a : p ∈ A <;> by_cases b : p ∈ B <;>
    simp [arc,state,a,b,Real.sq_sqrt hl.le,abs_of_pos hl]

theorem gate_ball (I B : Finset ℕ) (N : ℕ) (hi : ∀ p ∈ I, 1 < p) (hb : B ⊆ I) (hn : 0 < N) :
    (∏ p ∈ B, p)^2 ≤ N ↔ 2 * editCost I ∅ B ≤ Real.log N := by
  have h : editCost I ∅ B = ∑ p ∈ B, Real.log p := by
    rw [change_square _ _ _ hi]
    symm
    calc
      _ = ∑ p ∈ B, (state ∅ p - state B p)^2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hi p (hb hp))
        simp [state,hp,Real.sq_sqrt hl.le]
      _ = _ := Finset.sum_subset hb fun p _ hp => by simp [state,hp]
  rw [h,gate_calibration B N hn (fun p hp => Nat.zero_lt_of_lt (hi p (hb hp)))]

end
end Xinghan
