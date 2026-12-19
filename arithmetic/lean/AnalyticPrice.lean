import AnalyticStar
namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}

variable {L : ℚ}

def supply (N j : ℕ) (T : Finset ℕ) (L : ℚ) : Prop :=
  ∀ p ∈ T, ∀ q ∈ label N p, L ≤ load N (solos N j) q

theorem supply_tangent (hL : 0 ≤ L) (hr : supply N j T L) (hw : allowed N w) (x : ℚ) :
    2*L*x*(∑ q ∈ primePool N, load N T q * e w q) ≤
      x^2 * energy N (solos N j) w + L * ∑ q ∈ primePool N, (load N T q)^2 := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (solo_charge j hw) (sq_nonneg x)) le_rfl)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases h : (T.filter fun p => q ∈ label N p).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨ht,hq⟩ := mem_filter.mp hp
    have h₁ := hr p ht q hq
    nlinarith only [mul_nonneg hL (sq_nonneg (x*e w q-load N T q)),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg x) (sq_nonneg (e w q)))]
  · have hm : load N T q = 0 := by simp [load,not_nonempty_iff_eq_empty.mp h]
    rw [hm]
    have hn : 0 ≤ load N (solos N j) q := by unfold load; positivity
    nlinarith only [mul_nonneg (sq_nonneg x) (mul_nonneg hn (sq_nonneg (e w q)))]

theorem weighted_tangent {k : ℕ} (ht : pack N j T) (hL : 0 ≤ L) (hr : supply N j T L)
    (hc : ∀ p ∈ T, (label N p).card = k) (hw : allowed N w) (x : ℚ) :
    2*L*x*((k:ℚ)-1)*T.card ≤ x^2 * energy N (activeRows N j) w +
      L * (∑ q ∈ primePool N, (load N T q)^2) + L^2*T.card := by
  have hd : Disjoint (solos N j) T := by
    refine disjoint_left.mpr fun p hp hg => ?_
    have he := (ht.2 p hg).1
    rw [(mem_filter.mp hp).2] at he
    omega
  have hs : energy N (solos N j) w + energy N T w ≤ energy N (activeRows N j) w := by
    unfold energy
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg
      (union_subset (filter_subset _ _) ht.1) (fun _ _ _ => sq_nonneg _)
  have hp : ∀ p ∈ T, 2*L*x*((k:ℚ)-1) ≤ (2*L*x*(∑ q ∈ label N p, e w q)) +
      x^2*(residual N w p)^2 + L^2 := by
    intro p hh
    unfold e residual
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,hc _ hh,
      thinRow _ _ (activeNZ _ _ _ (ht.1 hh)) w hw.1 hw.2 (ht.2 _ hh).2]
    change _ ≤ 2*L*x*((k:ℚ)+∑ q ∈ label N p, w q) +
      x^2*(1+∑ q ∈ label N p,w q)^2 + L^2
    nlinarith only [sq_nonneg (x*(1+∑ q ∈ label N p,w q)+L)]
  have hx := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_const,nsmul_eq_mul,load_sum] at hx
  have hm : (∑ p ∈ T, (residual N w p)^2) = energy N T w := rfl
  rw [hm] at hx
  have hb := mul_le_mul_of_nonneg_left hs (sq_nonneg x)
  linarith only [hx,hb,supply_tangent hL hr hw x]

theorem repeated_degree (N : ℕ) (T : Finset ℕ) (K : ℕ)
    (hc : ∀ p ∈ T, (label N p).card = 2) 
    (hi : ∀ p ∈ T, (T.filter fun r => label N r = label N p).card ≤ K) :
    (∑ q ∈ primePool N, (load N T q)^2) ≤ (T.card:ℚ)*((T.card:ℚ)+K) := by
  simp_rw [sq]
  rw [← load_sum _ _ (load N T),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (hc p hp)
  rw [he,sum_insert (by simp [hab]),sum_singleton]
  let A := T.filter fun r => a ∈ label N r
  let B := T.filter fun r => b ∈ label N r
  have hu : A ∪ B ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have hi' : A ∩ B ⊆ T.filter (fun r => label N r = label N p) := by
    intro r hr
    obtain ⟨ha,hb⟩ := mem_inter.mp hr
    obtain ⟨hT,ha'⟩ := mem_filter.mp ha
    have hs : label N p ⊆ label N r := by simp [he,insert_subset_iff,ha',(mem_filter.mp hb).2]
    have hpr := eq_of_subset_of_card_le hs (by rw [hc r hT,hc p hp])
    exact mem_filter.mpr ⟨hT,hpr.symm⟩
  have hh : A.card + B.card ≤ T.card + K := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card hu) ((card_le_card hi').trans (hi p hp))
  unfold load
  exact_mod_cast hh

end Xinghan.Sharp

namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j K : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ} {L : ℚ}

theorem repeated_price (ht : pack N j T) (hL : 0 < L) (hr : supply N j T L)
    (hc : ∀ p ∈ T, (label N p).card = 2)
    (hi : ∀ p ∈ T, (T.filter fun r => label N r = label N p).card ≤ K)
    (hw : allowed N w) :
    L * (T.card:ℚ) ≤ (L+T.card+K) * energy N (activeRows N j) w := by
  have h := weighted_tangent ht hL.le hr hc hw (L+T.card+K)
  have hh := mul_le_mul_of_nonneg_left (repeated_degree N T K hc hi) hL.le
  norm_num at h
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < L+T.card+K by positivity)
  linarith only [h,hh]

theorem simple_price (ht : pack N j T) (hL : 0 < L) (hr : supply N j T L)
    (hc : ∀ p ∈ T, (label N p).card = 2) (hi : Set.InjOn (label N) (↑T)) (hw : allowed N w) :
    L * (T.card:ℚ) ≤ (L+T.card+1) * energy N (activeRows N j) w := by
  have hh : ∀ p ∈ T, (T.filter fun r => label N r = label N p).card ≤ 1 := by
    intro p _
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact hi ha hb (ha'.trans hb'.symm)
  simpa using repeated_price ht hL hr hc hh hw

theorem image_price (ht : pack N j T) (hL : 0 < L) (hr : supply N j T L)
    (hc : ∀ p ∈ T, (label N p).card = 2) (hw : allowed N w) :
    L * ((T.image (label N)).card:ℚ) ≤
      (L+(T.image (label N)).card+1) * energy N (activeRows N j) w := by
  obtain ⟨U,hu,hcard,hf⟩ := representatives N T
  have ht' : pack N j U := ⟨hu.trans ht.1,fun _ h => ht.2 _ (hu h)⟩
  have hr' : supply N j U L := fun _ h => hr _ (hu h)
  rw [← hcard]
  exact simple_price ht' hL hr' (fun _ h => hc _ (hu h)) hf hw

theorem three (ht : pack N j T) (hr : supply N j T 8)
    (hc : ∀ p ∈ T, (label N p).card = 2) (hm : 3 ≤ (T.image (label N)).card)
    (hw : allowed N w) : 2 ≤ energy N (activeRows N j) w := by
  have h := image_price ht (by norm_num : (0:ℚ)<8) hr hc hw
  have hh : (3:ℚ) ≤ (T.image (label N)).card := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show (0:ℚ)< 8+(T.image (label N)).card+1 by positivity)
  linarith only [h,hh]

end Xinghan.Sharp
