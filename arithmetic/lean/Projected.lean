import Reduction

namespace Xinghan

def pulse (B X : Finset ℕ) : ℚ := if B ⊆ X then 1 else 0

def gates (I : Finset ℕ) (m T : ℕ) :=
  (queries I m).filter fun C => (∏ p ∈ C, p)^2 ≤ T

theorem subsetCost {B C : Finset ℕ} (h : C ⊆ B)
    (hp : ∀ p ∈ B, 1 ≤ p) :
    (∏ p ∈ C, p)^2 ≤ (∏ p ∈ B, p)^2 := by
  have hpos : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p h => hp p h
  exact Nat.pow_le_pow_left (Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset C B (fun i => i) h)) 2

/-- Project to the inputs of the original test before interpolation.
Every resulting query costs at most the input product of that test. -/
theorem projectGate (I B : Finset ℕ) (P : Finset (Finset ℕ)) (T : ℕ)
    (h₀ : ∅ ∈ P) (hb : B.Nonempty) (hs : B ⊆ I)
    (hp : ∀ p ∈ B, 1 ≤ p) (ht : (∏ p ∈ B, p)^2 ≤ T) :
    ∃ c : Finset ℕ → ℚ, ∀ X ∈ P,
      pulse B X = ∑ C ∈ gates I P.card T, c C * pulse C X := by
  let R := P.image (fun X => X ∩ B)
  have hr : ∅ ∈ R := Finset.mem_image.mpr ⟨∅, h₀, Finset.empty_inter _⟩
  have hsub : ∀ Y ∈ R, Y ⊆ B := by
    intro Y hY
    obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hY
    exact Finset.inter_subset_right
  have hz : pulse B ∅ = 0 := by simp [pulse, hb.ne_empty]
  obtain ⟨a,ha⟩ := Conjectures.Goldbach.Hpi18vPatternDegree B R hr hsub (pulse B) hz
  let U := queries B R.card
  have hu : U ⊆ gates I P.card T := by
    intro C hC
    obtain ⟨hc,hn,hd⟩ := Finset.mem_filter.mp hC
    have hcb := Finset.mem_powerset.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hcb.trans hs),hn,hd.trans (Nat.log_mono_right Finset.card_image_le)⟩,
      (subsetCost hcb hp).trans ht⟩
  refine ⟨fun C => if C ∈ U then a C else 0, fun X hX => ?_⟩
  have he : pulse B X = pulse B (X ∩ B) := by simp [pulse, Finset.subset_inter_iff]
  have hf : U.filter (fun C => C ⊆ X) = queries (X ∩ B) R.card := by
    rw [← restrictQueries B (X ∩ B) R.card Finset.inter_subset_right]
    ext C
    simp only [U,Finset.mem_filter,Finset.subset_inter_iff]
    exact ⟨fun h => ⟨h.1,h.2,Finset.mem_powerset.mp (Finset.mem_filter.mp h.1).1⟩,
      fun h => ⟨h.1,h.2.1⟩⟩
  rw [he, show pulse B (X ∩ B) = ∑ C ∈ queries (X ∩ B) R.card, a C from
    ha _ (Finset.mem_image_of_mem _ hX), ← hf, Finset.sum_filter]
  calc
    _ = ∑ C ∈ U, (if C ∈ U then a C else 0) * pulse C X := by
      refine Finset.sum_congr rfl fun C hc => ?_
      simp [hc,pulse]
    _ = _ := Finset.sum_subset hu fun C _ hc => by simp [hc]

end Xinghan

namespace Xinghan

/-- A linear combination of affordable tests. The entire row vector,
not only the sum of its squares, is unchanged. -/
theorem gateMix (I : Finset ℕ) (P : Finset (Finset ℕ)) (T : ℕ)
    (h₀ : ∅ ∈ P) (D : Finset ℕ) (b : ℕ → Finset ℕ) (v : ℕ → ℚ)
    (hd : ∀ d ∈ D, (b d).Nonempty ∧ b d ⊆ I ∧ (∀ p ∈ b d, 1 ≤ p) ∧
      (∏ p ∈ b d, p)^2 ≤ T) :
    ∃ c : Finset ℕ → ℚ, ∀ X ∈ P,
      (∑ d ∈ D, v d * pulse (b d) X) = ∑ C ∈ gates I P.card T, c C * pulse C X := by
  classical
  have h (d : ℕ) : ∃ a : Finset ℕ → ℚ, ∀ X ∈ P, d ∈ D →
      pulse (b d) X = ∑ C ∈ gates I P.card T, a C * pulse C X := by
    by_cases hm : d ∈ D
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hd d hm
      obtain ⟨a,ha⟩ := projectGate I _ P T h₀ h₁ h₂ h₃ h₄
      exact ⟨a,fun X hx _ => ha X hx⟩
    exact ⟨0,fun _ _ hf => (hm hf).elim⟩
  choose a ha using h
  refine ⟨fun C => ∑ d ∈ D, v d * a d C, fun X hx => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := gates I P.card T)]
  refine Finset.sum_congr rfl fun d hm => ?_
  rw [ha d X hx hm, Finset.mul_sum]
  simp only [mul_assoc]

def primePool (N : ℕ) := (Finset.range (N+1)).filter
  (fun p => Nat.Prime p ∧ p^3 ≤ N)

theorem univ_mem {N p : ℕ} : p ∈ primePool N ↔ Nat.Prime p ∧ p^3 ≤ N := by
  simp only [primePool, Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have : p ≤ p^3 := Nat.le_self_pow (by decide) p
  omega

theorem eval_support (N z : ℕ) (hz : z ≠ 0) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (∑ d ∈ z.divisors, w d) =
    1 - ∑ d ∈ w.support.erase 1, (-w d) * pulse d.primeFactors (small N z) := by
  have h1 : 1 ∈ w.support := Finsupp.mem_support_iff.mpr (by rw [hw.1]; norm_num)
  calc
    _ = ∑ d ∈ w.support, if d ∣ z then w d else 0 := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset (fun d h => Nat.mem_divisors.mpr
        ⟨(Finset.mem_filter.mp h).2,hz⟩) ?_
      intro d hd hn
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne,(Nat.mem_divisors.mp hd).1⟩)
    _ = _ := by
      rw [← Finset.add_sum_erase _ _ h1, ite_eq_left (one_dvd z), hw.1, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨_,sf,hf⟩ := hw.2 d (Finset.mem_erase.mp hd).2
      have he := (prodOK N d.primeFactors
        (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr,hf r hr⟩)).2.2 z hz
      rw [Nat.prod_primeFactors_of_squarefree sf] at he
      by_cases h : d ∣ z <;> simp [pulse,← he,h]

def cheap (N : ℕ) (Z : Finset ℕ) := gates (primePool N) (patterns N Z).card N

theorem compressRows (N : ℕ) (Z : Finset ℕ) (hz : ∀ p ∈ Z, N-p ≠ 0)
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    ∃ c : Finset ℕ → ℚ, ∀ p ∈ Z,
      (∑ d ∈ (N-p).divisors, w d) =
        1 - ∑ B ∈ cheap N Z, c B * pulse B (small N (N-p)) := by
  have hd : ∀ d ∈ w.support.erase 1, d.primeFactors.Nonempty ∧ d.primeFactors ⊆ primePool N ∧
      (∀ p ∈ d.primeFactors, 1 ≤ p) ∧ (∏ p ∈ d.primeFactors, p)^2 ≤ N := by
    intro d hd
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hd
    obtain ⟨hle,hsf,hf⟩ := hw.2 _ hm
    have he := Nat.prod_primeFactors_of_squarefree hsf
    refine ⟨Finset.nonempty_iff_ne_empty.mpr ?_,fun p hp => univ_mem.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,hf p hp⟩,
      fun p hp => (Nat.prime_of_mem_primeFactors hp).pos,by rwa [he]⟩
    intro h
    rw [h, Finset.prod_empty] at he
    exact hn he.symm
  obtain ⟨c,hc⟩ := gateMix (primePool N) (patterns N Z) N (Finset.mem_insert_self _ _)
    (w.support.erase 1) Nat.primeFactors (fun d => -w d) hd
  refine ⟨c, fun p hp => ?_⟩
  rw [eval_support N _ (hz p hp) w hw]
  exact congrArg (fun z : ℚ => 1-z) (hc _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)))

end Xinghan

namespace Xinghan

/-- Exact equality of the frozen model's feasible residual vectors with
the low-order, product-constrained model. The degree cap is free. -/
theorem rowEquivalence (N : ℕ) (Z : Finset ℕ) (hN : 0 < N)
    (hz : ∀ p ∈ Z, N-p ≠ 0) (r : ℕ → ℚ) :
    (∃ w : ℕ →₀ ℚ, allowed N w ∧ ∀ p ∈ Z,
      r p = ∑ d ∈ (N-p).divisors, w d) ↔
    (∃ c : Finset ℕ → ℚ, ∀ p ∈ Z, r p =
      1 - ∑ B ∈ cheap N Z, c B * pulse B (small N (N-p))) := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨c,hc⟩ := compressRows N Z hz w hw
    exact ⟨c, fun p hp => (he p hp).trans (hc p hp)⟩
  rintro ⟨c,hc⟩
  have hq : ∀ B ∈ cheap N Z, B.Nonempty ∧
      (∀ p ∈ B, Nat.Prime p ∧ p^3 ≤ N) ∧ (∏ p ∈ B, p)^2 ≤ N := by
    intro B hb
    obtain ⟨h,hs⟩ := Finset.mem_filter.mp hb
    obtain ⟨hm,hn,_⟩ := Finset.mem_filter.mp h
    exact ⟨hn,fun p hp => univ_mem.mp (Finset.mem_powerset.mp hm hp),hs⟩
  obtain ⟨w,h1,hw,he⟩ := realizeWeights N _ c hN hq
  refine ⟨w,⟨h1,hw⟩,fun p hp => ?_⟩
  rw [hc p hp, he _ (hz p hp), Finset.sum_filter]
  simp [pulse]

end Xinghan
