import AnalyticMoment
namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j : ℕ} {T R : Finset ℕ} {w : ℕ →₀ ℚ}

def support (N j : ℕ) (R : Finset ℕ) :=
  (pairs N j).filter fun x =>
    (R.filter fun p => x.1 ∈ label N p ∧ x.2 ∈ label N p).Nonempty

def deficit (w : ℕ →₀ ℚ) (x : ℕ × ℕ) :=
  max 0 ((18/121:ℚ)^2/(1+(9/11)^2) - (e w x.1 * e w x.2)^2)

theorem local_count (A : Finset ℕ) (F : Finset (ℕ × ℕ)) (ha : 2 ≤ A.card)
    (hf : ∀ x ∈ F, x.1 < x.2 ∧ x.1 ∈ A ∧ x.2 ∈ A) :
    F.card ≤ (A.card - 1)^2 := by
  have hh := card_pos.mp (show 0 < A.card by omega)
  have hs : F ⊆ A.erase (A.max' hh) ×ˢ A.erase (A.min' hh) := by
    intro x hx
    obtain ⟨he,hm,hn⟩ := hf x hx
    exact mem_product.mpr ⟨mem_erase.mpr ⟨(he.trans_le (le_max' _ _ hn)).ne,hm⟩,
      mem_erase.mpr ⟨((min'_le _ _ hm).trans_lt he).ne',hn⟩⟩
  have hc := card_le_card hs
  rwa [card_product,card_erase_of_mem (max'_mem A hh),card_erase_of_mem (min'_mem A hh),
    ←sq] at hc

/-- A label pair accounts for only 1/(k-1) of the residual error
of a row with k labels. This avoids multiplying that error by k choose 2. -/
theorem pair_deficit {p a b : ℕ} (ht : pack N j T) (hp : p ∈ T) (hw : allowed N w)
    (hs : Disjoint (label N p) (missing N j T ∪ heavy N j w))
    (ha : a ∈ label N p) (hb : b ∈ label N p) (hab : a < b) :
    (↑((label N p).card-1) : ℚ)^2 * deficit w (a,b) ≤ (residual N w p)^2 := by
  obtain ⟨hk,hu⟩ := ht.2 p hp
  have hv (q : ℕ) (hq : q ∈ label N p) : e w q ≤ 9/11 := by
    have hx := disjoint_left.mp hs hq
    have hh := seen hp hq (fun h => hx (mem_union_left _ h))
    exact le_of_not_gt fun h => hx (mem_union_right _ (mem_filter.mpr ⟨hh,h⟩))
  have hs' : ({a,b} : Finset ℕ) ⊆ label N p := by simp [insert_subset_iff,ha,hb]
  let k : ℚ := ↑((label N p).card-1)
  have h₀ : 1 ≤ k := by unfold k; exact_mod_cast (by omega : 1 ≤ (label N p).card-1)
  have hsum : (∑ q ∈ label N p, w q) ≤ w a + w b - (k-1)*(2/11) := by
    have hq : (∑ q ∈ label N p \ {a,b}, w q) ≤ ∑ _q ∈ label N p \ {a,b}, -(2/11:ℚ) := by
      refine sum_le_sum fun i hi => ?_
      have hm := hv _ (mem_sdiff.mp hi).1
      unfold e at hm
      linarith
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs',card_pair hab.ne,
      Nat.cast_sub hk] at hq
    unfold k
    rw [Nat.cast_sub (by omega : 1 ≤ (label N p).card),← sum_sdiff hs']
    simp only [sum_insert (show a ∉ ({b}:Finset ℕ) by simp [hab.ne]),sum_singleton]
    norm_num at hq ⊢
    linarith
  have hr : k*(18/121) ≤ e w a * e w b - 9/11 * residual N w p := by
    unfold residual
    rw [thinRow _ _ (activeNZ N j p (ht.1 hp)) w hw.1 hw.2 hu]
    change k*(18/121) ≤ e w a * e w b - 9/11 * (1 + ∑ q ∈ label N p,w q)
    have h₃ := mul_nonneg (sub_nonneg.mpr (hv a ha)) (sub_nonneg.mpr (hv b hb))
    unfold e at h₃ ⊢
    nlinarith only [h₃,hsum]
  let u := e w a * e w b
  let r := residual N w p
  have h₂ : (k*(18/121))^2 ≤ (1+(9/11)^2)*(u^2+r^2) := by
    refine (pow_le_pow_left₀ (mul_nonneg (by linarith only [h₀]) (by norm_num)) hr 2).trans ?_
    change (u-9/11*r)^2 ≤ _
    nlinarith only [sq_nonneg (9/11*u+r)]
  have h₃ : u^2 ≤ k^2*u^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h₀)
  change k^2 * max 0 ((18/121:ℚ)^2/(1+(9/11)^2) - u^2) ≤ r^2
  rcases max_choice 0 ((18/121:ℚ)^2/(1+(9/11)^2) - u^2) with h|h
  · rw [h,mul_zero]; exact sq_nonneg _
  · rw [h]
    linarith only [h₂,h₃]

theorem row_deficit {p : ℕ} (ht : pack N j T) (hp : p ∈ T) (hw : allowed N w)
    (hs : Disjoint (label N p) (missing N j T ∪ heavy N j w))
    (F : Finset (ℕ × ℕ)) (hf : ∀ x ∈ F, x.1 < x.2 ∧ x.1 ∈ label N p ∧ x.2 ∈ label N p) :
    ∑ x ∈ F, deficit w x ≤ (residual N w p)^2 := by
  have hh := (ht.2 p hp).1
  have hk : (0:ℚ) < ↑((label N p).card-1) := by
    exact_mod_cast (by omega : 0 < (label N p).card-1)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  rw [mul_sum]
  refine le_trans (b:=∑ _x ∈ F,(residual N w p)^2) ?_ ?_
  · refine sum_le_sum fun x hx => ?_
    obtain ⟨he,ha,hb⟩ := hf x hx
    exact pair_deficit ht hp hw hs ha hb he
  · rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast local_count (label N p) F hh hf

end Xinghan.Sharp

namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j : ℕ} {T R : Finset ℕ} {w : ℕ →₀ ℚ}

theorem support_deficit (ht : pack N j T) (hw : allowed N w)
    (hr : R ⊆ avoid N T (missing N j T ∪ heavy N j w)) :
    ∑ x ∈ support N j R, deficit w x ≤ energy N T w := by
  let S := support N j R
  let P := fun (x : ℕ × ℕ) (p : ℕ) => x.1 ∈ label N p ∧ x.2 ∈ label N p
  have h₁ : (∑ x ∈ S, deficit w x) ≤
      ∑ x ∈ S, ∑ p ∈ R, if P x p then deficit w x else 0 := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨p,hp⟩ := (mem_filter.mp hx).2
    have hh : p ∈ R.filter (P x) := hp
    rw [← sum_filter]
    exact single_le_sum (f:=fun _ => deficit w x) (fun _ _ => le_max_left _ _) hh
  rw [sum_comm] at h₁
  have hh : energy N R w ≤ energy N T w :=
    sum_le_sum_of_subset_of_nonneg (hr.trans (filter_subset _ _)) (fun _ _ _ => sq_nonneg _)
  refine h₁.trans (le_trans ?_ hh)
  refine sum_le_sum fun p hp => ?_
  rw [← sum_filter]
  obtain ⟨hm,hs⟩ := mem_filter.mp (hr hp)
  refine row_deficit ht hm hw hs _ (fun x hx => ?_)
  obtain ⟨hxS,hxP⟩ := mem_filter.mp hx
  exact ⟨(mem_filter.mp (mem_filter.mp hxS).1).2.1,hxP⟩

/-- This bound counts DISTINCT observed label pairs, with no upper
bound on pair multiplicity and no growth with N. -/
theorem support_cover (ht : pack N j T) (hw : allowed N w)
    (he : energy N (activeRows N j) w < 2) :
    ∃ B ⊆ visible N j, B.card ≤ 2 ∧
      (∑ q ∈ B, load N (solos N j) q) ≤ 2 ∧
      (support N j (avoid N T (missing N j T ∪ B))).card ≤ 150 := by
  refine ⟨heavy N j w,filter_subset _ _,heavy_card hw he,heavy_budget hw he,?_⟩
  let R := avoid N T (missing N j T ∪ heavy N j w)
  let S := support N j R
  have h₁ := support_deficit ht hw (Subset.refl R)
  have h₂ : (∑ x ∈ S, (e w x.1 * e w x.2)^2) ≤ axisMass N j w := by
    have hx : S ⊆ pairs N j := filter_subset _ _
    refine le_trans (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)) ?_
    have hl : 0 ≤ axisMass N j w := sum_nonneg fun _ _ => sq_nonneg _
    have hu : axisMass N j w < 2 := total_unweighted hw he
    nlinarith only [hl,hu,pair_square N j w]
  have h₃ : (S.card:ℚ) * ((18/121:ℚ)^2/(1+(9/11)^2)) < 2 := by
    refine lt_of_le_of_lt ?_ ((split_mass ht hw).trans_lt he)
    refine le_trans ?_ (add_le_add h₂ h₁)
    rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sub_le_iff_le_add']
    exact le_max_right _ _
  have h₄ : (S.card:ℚ) < 151 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast h₄ : S.card < 151)

def spread (N j : ℕ) : Prop :=
  ∃ T, pack N j T ∧
    ∀ B ⊆ visible N j, B.card ≤ 2 → (∑ q ∈ B, load N (solos N j) q) ≤ 2 →
      150 < (support N j (avoid N T (missing N j T ∪ B))).card

theorem spread_energy (h : spread N j) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  obtain ⟨T,ht,hx⟩ := h
  by_contra! he
  obtain ⟨B,hb,hcard,hload,hc⟩ := support_cover ht hw he
  exact (hx B hb hcard hload).not_ge hc

theorem spread_refutation {J j : ℕ} (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → J ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → spread (2*m) j) :
    ¬ Prepared := by
  refine Parity.frontier.mpr ⟨j,hj,J,fun m hm hk hn h4 hs hg => ?_⟩
  by_cases hf : shortFalls m j
  · exact Or.inr ((Parity.complete _ _ (by omega)).mpr
      (fun _ hw => spread_energy (h m hm hk hn h4 hs hg hf) hw))
  · unfold shortFalls at hf
    push Not at hf
    exact Or.inl hf

end Xinghan.Sharp
