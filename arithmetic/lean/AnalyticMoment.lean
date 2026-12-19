import Analytic
namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j K : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}

def pairs (N j : ℕ) := ((visible N j) ×ˢ (visible N j)).filter
  fun x => x.1 < x.2 ∧ N < (x.1*x.2)^2

def pairMass (N j : ℕ) (w : ℕ →₀ ℚ) (p : ℕ) :=
  ∑ x ∈ pairs N j, if x.1*x.2 ∣ N-p then (e w x.1 * e w x.2)^2 else 0

def axisMass (N j : ℕ) (w : ℕ →₀ ℚ) :=
  ∑ q ∈ visible N j, (e w q)^2

def congestion (N j : ℕ) (T : Finset ℕ) (K : ℕ) :=
  ∀ x ∈ pairs N j, (T.filter (fun p => x.1*x.2 ∣ N-p)).card ≤ K

theorem solo_charge (j : ℕ) (hw : allowed N w) :
    ∑ q ∈ primePool N, load N (solos N j) q * (e w q)^2 ≤ energy N (solos N j) w := by
  rw [← load_sum _ _ (fun q => (e w q)^2)]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hm,hs⟩ := mem_filter.mp hp
  obtain ⟨q,hq⟩ := card_eq_one.mp hs
  have hr : ∀ a ∈ small N (N-p), ∀ b ∈ small N (N-p), a ≠ b → N < (a*b)^2 := by
    unfold label at hq
    simp [hq]
  rw [thinRow N _ (activeNZ N j p hm) w hw.1 hw.2 hr]
  change (∑ r ∈ label N p, (e w r)^2) ≤ (1 + ∑ r ∈ label N p, w r)^2
  rw [hq,sum_singleton,sum_singleton]
  exact le_rfl

theorem split_mass (ht : pack N j T) (hw : allowed N w) :
    axisMass N j w + energy N T w ≤ energy N (activeRows N j) w := by
  have h₁ : axisMass N j w ≤ energy N (solos N j) w := by
    refine (le_trans ?_ (solo_charge j hw))
    have h : visible N j ⊆ primePool N := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h ?_)
    · exact sum_le_sum fun q hq => le_mul_of_one_le_left (sq_nonneg _) (used hq)
    · intro q _ _
      unfold load
      positivity
  have hd : Disjoint (solos N j) T := by
    refine disjoint_left.mpr fun p hp hg => ?_
    have he := (ht.2 p hg).1
    rw [(mem_filter.mp hp).2] at he
    omega
  refine (add_le_add h₁ le_rfl).trans ?_
  unfold energy
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (filter_subset _ _) ht.1) (fun _ _ _ => sq_nonneg _)

theorem pair_square (N j : ℕ) (w : ℕ →₀ ℚ) :
    2 * (∑ x ∈ pairs N j,(e w x.1 * e w x.2)^2) ≤ (axisMass N j w)^2 := by
  let A := visible N j
  let S := pairs N j
  let F := fun x : ℕ × ℕ => (e w x.1 * e w x.2)^2
  let swap : ℕ × ℕ ↪ ℕ × ℕ := ⟨Prod.swap, Prod.swap_injective⟩
  have h₁ : (∑ x ∈ A ×ˢ A, F x) = (axisMass N j w)^2 := by
    unfold F axisMass
    rw [sum_product,sq]
    simp only [mul_pow, ← mul_sum,← sum_mul]
    rfl
  have hd : Disjoint S (S.map swap) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨b,hbS,rfl⟩ := mem_map.mp hb
    exact (mem_filter.mp hbS).2.1.not_gt (mem_filter.mp ha).2.1
  have hs : S ∪ S.map swap ⊆ A ×ˢ A := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨b,hb,rfl⟩ := mem_map.mp h
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hb).1
      exact mem_product.mpr ⟨h₂,h₁⟩
  have h₃ := (sum_le_sum_of_subset_of_nonneg hs
    (f:= F) (fun _ _ _ => sq_nonneg _)).trans h₁.le
  have heq : (∑ a ∈ S.map swap, F a) = ∑ a ∈ S, F a := by
    rw [sum_map]
    exact sum_congr rfl fun x _ => congrArg (·^2) (mul_comm _ _)
  rw [sum_union hd, heq,← two_mul] at h₃
  exact h₃

theorem mass_cap (hc : congestion N j T K) (w : ℕ →₀ ℚ) :
    2 * (∑ p ∈ T,pairMass N j w p) ≤ K * (axisMass N j w)^2 := by
  have hs : (∑ p ∈ T,pairMass N j w p) ≤
      (K:ℚ) * (∑ x ∈ pairs N j,(e w x.1 * e w x.2)^2) := by
    unfold pairMass
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc x hx)) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℚ) ≤ 2)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pair_square N j w) (by positivity)

theorem pair_lower {p : ℕ} (ht : pack N j T) (hp : p ∈ T) (hw : allowed N w)
    (hs : Disjoint (label N p) (missing N j T ∪ heavy N j w)) (K : ℕ) :
    (K:ℚ) * (18/121)^2 ≤ ((K:ℚ)+(9/11)^2) *
       (pairMass N j w p + (K:ℚ)*(residual N w p)^2) := by
  obtain ⟨ha,hu⟩ := ht.2 p hp
  have hv (q : ℕ) (hq : q ∈ label N p) : q ∈ visible N j ∧ e w q ≤ 9/11 := by
    have hx := disjoint_left.mp hs hq
    have hh := seen hp hq (fun h => hx (mem_union_left _ h))
    exact ⟨hh,le_of_not_gt fun h => hx (mem_union_right _ (mem_filter.mpr ⟨hh,h⟩))⟩
  obtain ⟨a,ha,b,hb,hab⟩ : ∃ a ∈ label N p, ∃ b ∈ label N p, a < b := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp ha
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,ha,b,hb,h⟩
    · exact ⟨b,hb,a,ha,h⟩
  have hs' : ({a,b} : Finset ℕ) ⊆ label N p := by simp [insert_subset_iff,ha,hb]
  have hsum : (∑ q ∈ label N p, w q) ≤ w a + w b := by
    have hq : (∑ q ∈ label N p \ {a,b}, w q) ≤ 0 := by
      refine sum_nonpos fun i hi => ?_
      have hm := (hv _ (mem_sdiff.mp hi).1).2
      unfold e at hm
      linarith
    rw [← sum_sdiff hs']
    simp only [sum_insert (show a ∉ ({b}:Finset ℕ) by simp [hab.ne]),sum_singleton]
    linarith
  have hd := hu _ ha _ hb hab.ne
  have hdiv : a*b ∣ N-p := by
    obtain ⟨h₁,_⟩ := mem_filter.mp ha
    obtain ⟨h₂,_⟩ := mem_filter.mp hb
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors h₁)
      (Nat.prime_of_mem_primeFactors h₂)).mpr hab.ne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors h₁) (Nat.dvd_of_mem_primeFactors h₂)
  have hr : (18:ℚ)/121 ≤ e w a * e w b - 9/11 * residual N w p := by
    unfold residual
    rw [thinRow _ _ (activeNZ N j p (ht.1 hp)) w hw.1 hw.2 hu]
    change (18:ℚ)/121 ≤ e w a * e w b - 9/11 * (1 + ∑ q ∈ label N p,w q)
    have h₁ := (hv a ha).2
    have h₂ := (hv b hb).2
    have h₃ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    unfold e at h₃ ⊢
    nlinarith only [h₃,hsum]
  have hm : (e w a * e w b)^2 ≤ pairMass N j w p := by
    have hx : (a,b) ∈ pairs N j :=
      mem_filter.mpr ⟨mem_product.mpr ⟨(hv a ha).1,(hv b hb).1⟩,hab,hd⟩
    unfold pairMass
    exact le_trans (by simp only [ite_eq_left hdiv]; exact le_rfl)
      (single_le_sum (f:=fun x : ℕ × ℕ =>
        if x.1*x.2 ∣ N-p then (e w x.1 * e w x.2)^2 else 0)
        (fun _ _ => by split <;> positivity) hx)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr 2)
    (Nat.cast_nonneg K)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl)
    (show (0:ℚ) ≤ (K:ℚ)+(9/11)^2 by positivity))
  nlinarith only [sq_nonneg (9/11*(e w a * e w b)+(K:ℚ)*residual N w p)]

end Xinghan.Sharp

namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j K : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}

/-- Ordered pair incidence is controlled by the largest overlap, not by
the largest single-label load. The exact rational bound is retained. -/
theorem moment_bound (ht : pack N j T) (hK : 0 < K) (hc : congestion N j T K)
    (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    ((avoid N T (missing N j T ∪ heavy N j w)).card : ℚ) * (18/121)^2 <
      2 * ((K:ℚ)+(9/11)^2) := by
  let B := avoid N T (missing N j T ∪ heavy N j w)
  let v := axisMass N j w
  let u := energy N T w
  have hv : 0 ≤ v := sum_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ u := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : v + u < 2 := (split_mass ht hw).trans_lt he
  have h₂ : v^2+2*u < 4 := by nlinarith
  have h₃ : (∑ p ∈ T, (pairMass N j w p + (K:ℚ)*(residual N w p)^2)) < 2*K := by
    rw [sum_add_distrib,← mul_sum]
    change (∑ p ∈ T, pairMass N j w p) + (K:ℚ)*u < 2*K
    have h₄ : 2 * (∑ p ∈ T,pairMass N j w p) ≤ K * v^2 := mass_cap hc w
    nlinarith only [h₄,mul_lt_mul_of_pos_left h₂ (show (0:ℚ)<K by positivity)]
  have h₅ : (K:ℚ) * ((B.card:ℚ)*(18/121)^2) ≤
      ((K:ℚ)+(9/11)^2) * (∑ p ∈ T,(pairMass N j w p + (K:ℚ)*(residual N w p)^2)) := by
    rw [mul_left_comm,← nsmul_eq_mul,← sum_const, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show B ⊆ T from filter_subset _ _) ?_)
    · exact sum_le_sum fun p hp => pair_lower ht (mem_filter.mp hp).1 hw (mem_filter.mp hp).2 K
    · intro p _ _
      have hh : 0 ≤ pairMass N j w p := sum_nonneg fun x _ => by split <;> positivity
      positivity
  have h₆ := h₅.trans_lt (mul_lt_mul_of_pos_left h₃
    (show (0:ℚ)<(K:ℚ)+(9/11)^2 by positivity))
  refine lt_of_mul_lt_mul_left ?_ (show (0:ℚ) ≤ K by positivity)
  convert h₆ using 1
  ring

theorem moment_cover (ht : pack N j T) (hK : 0 < K) (hc : congestion N j T K)
    (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    ∃ B ⊆ visible N j, B.card ≤ 2 ∧
      (∑ q ∈ B, load N (solos N j) q) ≤ 2 ∧
      (avoid N T (missing N j T ∪ B)).card ≤ 91*K+60 := by
  refine ⟨heavy N j w, filter_subset _ _, heavy_card hw he, heavy_budget hw he, ?_⟩
  have h₁ := moment_bound ht hK hc hw he
  have h₂ : ((avoid N T (missing N j T ∪ heavy N j w)).card : ℚ) <
      91*(K:ℚ)+60+1 := by linarith [show 0 ≤ (K:ℚ) by positivity]
  exact Nat.le_of_lt_succ (by exact_mod_cast h₂)

theorem analytic_sufficient (ht : pack N j T) (hK : 0 < K) (hc : congestion N j T K)
    (hx : ∀ B ⊆ visible N j, B.card ≤ 2 → (∑ q ∈ B, load N (solos N j) q) ≤ 2 →
      91*K+60 < (avoid N T (missing N j T ∪ B)).card)
    (hw : allowed N w) : 2 ≤ energy N (activeRows N j) w := by
  by_contra! he
  obtain ⟨B,hb,hcard,hload,hc'⟩ := moment_cover ht hK hc hw he
  exact (hx B hb hcard hload).not_ge hc'

theorem sqroot_congestion (ht : pack N j T) (hs : N ≤ K^2) : congestion N j T K :=
  fun _ hx => large_divisor_bound ht hs _ (mem_filter.mp hx).2.2

end Xinghan.Sharp
