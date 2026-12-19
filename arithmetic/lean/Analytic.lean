import Frontier

namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}

def visible (N j : ℕ) := (primePool N).filter fun q => 0 < load N (solos N j) q

def e (w : ℕ →₀ ℚ) (q : ℕ) := 1 + w q

def heavy (N j : ℕ) (w : ℕ →₀ ℚ) := (visible N j).filter fun q => 9/11 < e w q

def costly (N j : ℕ) (w : ℕ →₀ ℚ) := ((visible N j) ×ˢ (visible N j)).filter
  fun x => x.1 < x.2 ∧ 1/8 < e w x.1 * e w x.2

theorem label_pool {p q : ℕ} (h : q ∈ label N p) : q ∈ primePool N := by
  obtain ⟨hm,hu⟩ := mem_filter.mp h
  exact univ_mem.mpr ⟨Nat.prime_of_mem_primeFactors hm,hu⟩

theorem used {q : ℕ} (h : q ∈ visible N j) : 1 ≤ load N (solos N j) q := by
  have hh := (mem_filter.mp h).2
  unfold load at *
  exact_mod_cast (show 1 ≤ ((solos N j).filter (fun p => q ∈ label N p)).card by
    exact_mod_cast hh)

theorem seen {q p : ℕ} (hp : p ∈ T) (hq : q ∈ label N p) (h : q ∉ missing N j T) :
    q ∈ visible N j := by
  refine mem_filter.mpr ⟨label_pool hq,?_⟩
  by_contra! hn
  apply h
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,hq⟩,fun r hr h' => ?_⟩
  apply hn.not_gt
  unfold load
  exact_mod_cast card_pos.mpr (show ((solos N j).filter (fun s => q ∈ label N s)).Nonempty from
    ⟨r,mem_filter.mpr ⟨hr,h'⟩⟩)

theorem total_charge (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    ∑ q ∈ primePool N, load N (solos N j) q * (e w q)^2 < 2 := by
  rw [← load_sum _ _ (fun q => (e w q)^2)]
  refine lt_of_le_of_lt ?_ he
  have hsu : energy N (solos N j) w ≤ energy N (activeRows N j) w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ hsu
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

theorem subset_charge (hw : allowed N w) (he : energy N (activeRows N j) w < 2)
    {B : Finset ℕ} (hb : B ⊆ visible N j) :
    ∑ q ∈ B, load N (solos N j) q * (e w q)^2 < 2 := by
  have h := hb.trans (filter_subset _ _)
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg h ?_) (total_charge hw he)
  intro q _ _
  unfold load
  positivity

theorem heavy_budget (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    ∑ q ∈ heavy N j w, load N (solos N j) q ≤ 2 := by
  have h₁ : (∑ q ∈ heavy N j w, load N (solos N j) q) * (9/11:ℚ)^2 < 2 := by
    rw [sum_mul]
    refine lt_of_le_of_lt (sum_le_sum fun q hq => ?_)
      (subset_charge hw he (filter_subset _ _))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (mem_filter.mp hq).2.le 2)
      (by unfold load; positivity)
  by_contra! h
  have h₂ : 3 ≤ ∑ q ∈ heavy N j w, load N (solos N j) q := by
    unfold load at *
    norm_cast at h ⊢
  linarith

theorem heavy_card (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    (heavy N j w).card ≤ 2 := by
  have h := sum_le_sum (s:=heavy N j w) (f:=fun _ => (1:ℚ))
    (g:=load N (solos N j)) (fun _ hq => used (mem_filter.mp hq).1)
  have hh := h.trans (heavy_budget hw he)
  simpa using hh

theorem total_unweighted (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    ∑ q ∈ visible N j, (e w q)^2 < 2 := by
  exact lt_of_le_of_lt (sum_le_sum fun _ hq =>
    le_mul_of_one_le_left (sq_nonneg _) (used hq)) (subset_charge hw he (Subset.refl _))

end Xinghan.Sharp

namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}

theorem pair_budget (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    (costly N j w).card ≤ 127 := by
  let A := visible N j
  let S := costly N j w
  let F := fun x : ℕ × ℕ => (e w x.1)^2 * (e w x.2)^2
  let swap : ℕ × ℕ ↪ ℕ × ℕ := ⟨Prod.swap, Prod.swap_injective⟩
  have h₁ : (∑ x ∈ A ×ˢ A, F x) < 4 := by
    have hh := total_unweighted hw he
    have hp : 0 ≤ ∑ q ∈ A, (e w q)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have := pow_lt_pow_left₀ hh hp (by decide : 2 ≠ 0)
    unfold F
    rw [sum_product]
    simp only [← mul_sum,← sum_mul]
    unfold A at *
    linarith
  have h₂ : (S.card : ℚ) * (1/64) ≤ ∑ x ∈ S, F x := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    have h : (1:ℚ)/8 < e w x.1 * e w x.2 := (mem_filter.mp hx).2.2
    unfold F
    rw [← mul_pow]
    rw [show (1:ℚ)/64 = (1/8:ℚ)^2 from by norm_num]
    exact pow_le_pow_left₀ (by norm_num) h.le 2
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
  have h₃ := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))) h₁
  have heq : (∑ a ∈ S.map swap, F a) = ∑ a ∈ S, F a := by
    rw [sum_map]
    exact sum_congr rfl fun x _ => mul_comm _ _
  rw [sum_union hd, heq] at h₃
  have h₄ : (S.card : ℚ) < 128 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast h₄ : S.card < 128)

theorem collision {p : ℕ} (ht : pack N j T) (hp : p ∈ T) (hw : allowed N w)
    (hs : Disjoint (label N p) (missing N j T ∪ heavy N j w))
    (hr : -(1:ℚ)/36 < residual N w p) :
    ∃ x ∈ costly N j w, N < (x.1 * x.2)^2 ∧ x.1 * x.2 ∣ N-p := by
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
  refine ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨(hv a ha).1,(hv b hb).1⟩,hab,?_⟩,hd,hdiv⟩
  unfold residual at hr
  rw [thinRow _ _ (activeNZ N j p (ht.1 hp)) w hw.1 hw.2 hu] at hr
  change -(1:ℚ)/36 < 1 + ∑ q ∈ label N p,w q at hr
  have h₁ := (hv a ha).2
  have h₂ := (hv b hb).2
  have h₃ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  change (1:ℚ)/8 < e w a * e w b
  unfold e at *
  nlinarith only [h₃,hr,hsum]

end Xinghan.Sharp

namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j K : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}

def avoid (N : ℕ) (T B : Finset ℕ) := T.filter fun p => Disjoint (label N p) B

def low (N : ℕ) (T : Finset ℕ) (w : ℕ →₀ ℚ) :=
  T.filter fun p => residual N w p ≤ -(1:ℚ)/36

theorem low_small (ht : pack N j T) (he : energy N (activeRows N j) w < 2) :
    (low N T w).card ≤ 2591 := by
  have hs : energy N (low N T w) w ≤ energy N (activeRows N j) w :=
    sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans ht.1) (fun _ _ _ => sq_nonneg _)
  have hh : ((low N T w).card : ℚ) * (1/36)^2 < 2 := by
    refine lt_of_le_of_lt ?_ (hs.trans_lt he)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have h := (mem_filter.mp hp).2
    change _ ≤ (residual N w p)^2
    have hm : (1:ℚ)/36 ≤ -residual N w p := by linarith
    rw [← neg_sq (residual N w p)]
    exact pow_le_pow_left₀ (by norm_num) hm 2
  have h' : ((low N T w).card : ℚ) < 2592 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast h' : (low N T w).card < 2592)

theorem large_divisor_bound (ht : pack N j T) (hs : N ≤ K^2)
    (d : ℕ) (hd : N < d^2) : (T.filter (fun p => d ∣ N-p)).card ≤ K := by
  have h₀ : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have h₁ : N ≤ K*d := by
    rcases le_total d K with h|h
    · exact hd.le.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h)
    · exact hs.trans (by rw [sq]; exact Nat.mul_le_mul_left _ h)
  have h₂ := (div_load ht d h₀).trans
    ((div_le_iff₀ (show (0:ℚ) < d by positivity)).mpr (show (N:ℚ) ≤ (K:ℚ)*d by exact_mod_cast h₁))
  exact_mod_cast h₂

/-- Energy below the threshold forces all but O(√N) of the mixed
rows with observed singleton labels to meet at most two primes.
Their TOTAL singleton frequency is also at most two. -/
theorem sharp_cover (ht : pack N j T) (hs : N ≤ K^2)
    (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    ∃ B ⊆ visible N j, B.card ≤ 2 ∧
      (∑ q ∈ B, load N (solos N j) q) ≤ 2 ∧
      (avoid N T (missing N j T ∪ B)).card ≤ 2591 + 127*K := by
  refine ⟨heavy N j w,filter_subset _ _,heavy_card hw he,heavy_budget hw he,?_⟩
  let D := (costly N j w).filter fun x => N < (x.1*x.2)^2
  let F := fun x : ℕ × ℕ => T.filter fun p => x.1*x.2 ∣ N-p
  have hd : D.card ≤ 127 := (card_filter_le _ _).trans (pair_budget hw he)
  have hf : (D.biUnion F).card ≤ 127*K := by
    calc
      _ ≤ ∑ x ∈ D,(F x).card := card_biUnion_le
      _ ≤ ∑ _ ∈ D,K := sum_le_sum fun x hx =>
        large_divisor_bound ht hs _ (mem_filter.mp hx).2
      _ ≤ _ := by simpa using Nat.mul_le_mul_right K hd
  have sub : avoid N T (missing N j T ∪ heavy N j w) ⊆ low N T w ∪ D.biUnion F := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    rcases le_or_gt (residual N w p) (-(1:ℚ)/36) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    obtain ⟨x,hx,hh,hdvd⟩ := collision ht hp hw hd h
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨x,mem_filter.mpr ⟨hx,hh⟩,mem_filter.mpr ⟨hp,hdvd⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (low_small ht he) hf))

def escape2 (N j : ℕ) : Prop :=
  ∃ (T : Finset ℕ) (K : ℕ), pack N j T ∧ N ≤ K^2 ∧
    ∀ B ⊆ visible N j, B.card ≤ 2 → (∑ q ∈ B, load N (solos N j) q) ≤ 2 →
      2591 + 127*K < (avoid N T (missing N j T ∪ B)).card

theorem reduced (h : escape2 N j) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  obtain ⟨T,K,ht,hs,hbig⟩ := h
  by_contra! he
  obtain ⟨B,hb,hc,hq,hf⟩ := sharp_cover ht hs hw he
  exact (hbig B hb hc hq).not_ge hf

theorem refutation {J j : ℕ} (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → J ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → escape2 (2*m) j) :
    ¬ Prepared := by
  refine Parity.frontier.mpr ⟨j,hj,J,fun m hm hk hn h4 hs hg => ?_⟩
  by_cases hf : shortFalls m j
  · exact Or.inr ((Parity.complete _ _ (by omega)).mpr
      (fun _ hw => reduced (h m hm hk hn h4 hs hg hf) hw))
  · unfold shortFalls at hf
    push Not at hf
    exact Or.inl hf

end Xinghan.Sharp
