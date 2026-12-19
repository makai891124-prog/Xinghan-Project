import ShiftTable
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
set_option maxHeartbeats 1500000
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}
variable {A U V T : Finset ℕ}


variable (R : ℕ → ℕ → Prop) (c : ℚ)

noncomputable def copies (T : Finset ℕ) (x : ℕ) : ℕ := (T.filter (R x)).card

noncomputable def reserve (U T : Finset ℕ) : ℚ := ∑ x ∈ U, c ^ copies R T x

theorem insert_copies (a : d ∉ T) (x : ℕ) :
    copies R (insert d T) x = copies R T x + if R x d then 1 else 0 := by
  unfold copies
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [a])]
  simp

theorem keep (v : T ⊆ V) (x : ℕ) :
    copies R V x ≤ copies R (V \ T) x + T.card := by
  have e : V.filter (R x) ⊆ ((V \ T).filter (R x)) ∪ T := by
    intro b h
    obtain ⟨h,r⟩ := mem_filter.mp h
    by_cases f : b ∈ T
    · exact mem_union_right _ f
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,f⟩,r⟩)
  exact (card_le_card e).trans (card_union_le _ _)

theorem buy (lo : 0 ≤ c) (hi : c ≤ 1) (ne : (V \ T).Nonempty)
    (h : ∀ x ∈ U, t ≤ copies R (V \ T) x) :
    ∃ d ∈ V \ T, reserve R c U (insert d T) * (V \ T).card ≤
      reserve R c U T * ((V \ T).card - (1-c)*t) := by
  let W := V \ T
  let f := fun d => reserve R c U (insert d T)
  obtain ⟨d,a,b⟩ := exists_min_image W f ne
  have j := sum_le_sum b
  have bound : ∀ x ∈ U, (∑ i ∈ W, c ^ copies R (insert i T) x)
      ≤ c ^ copies R T x * (W.card - (1-c)*t) := by
    intro x g
    have e : ∀ i ∈ W, c ^ copies R (insert i T) x =
        c ^ copies R T x * (1 - if R x i then 1-c else 0) := by
      intro i u
      rw [insert_copies R (mem_sdiff.mp u).2, pow_add]
      split <;> simp
    rw [sum_congr rfl e, ← mul_sum,sum_sub_distrib,← sum_filter,sum_const,
      sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg lo _)
    rw [mul_comm _ (1-c)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by exact_mod_cast h x g) (sub_nonneg.mpr hi)) _
  rw [sum_const,nsmul_eq_mul,mul_comm] at j
  refine ⟨d,a,j.trans ?_⟩
  unfold f reserve
  rw [sum_comm,sum_mul]
  exact sum_le_sum bound

theorem many (lo : 0 ≤ c) (hi : c ≤ 1) (t0 : t ≤ V.card)
    (ne : 0 < V.card) (b : k ≤ V.card)
    (h : ∀ x ∈ U, t+k ≤ copies R V x) :
    ∃ T ⊆ V, T.card = k ∧
      reserve R c U T ≤ U.card * (1-(1-c)*t/V.card)^k := by
  induction k with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_⟩
    simp [reserve,copies]
  | succ k ih =>
    obtain ⟨T,v,u,m⟩ := ih (by omega) (fun x a => (Nat.le_succ _).trans (h x a))
    have e : (V \ T).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset v,u]; omega
    obtain ⟨d,g,j⟩ := buy R c (t := t) lo hi e (U := U) (fun x a => by
      have := keep R v x
      have := h x a
      omega)
    have p : 0 < ((V \ T).card : ℚ) := by exact_mod_cast card_pos.mpr e
    have r : ((V \ T).card : ℚ) ≤ V.card := by exact_mod_cast card_le_card sdiff_subset
    have n : 0 ≤ reserve R c U T := sum_nonneg fun _ _ => pow_nonneg lo _
    have f : 0 ≤ 1-(1-c)*t/V.card := by
      have w : (t : ℚ) ≤ V.card := by exact_mod_cast t0
      rw [sub_nonneg,div_le_iff₀ (by exact_mod_cast ne)]
      nlinarith [mul_nonneg lo (show 0 ≤ (t : ℚ) by positivity)]
    refine ⟨insert d T,insert_subset (mem_sdiff.mp g).1 v,
      by rw [card_insert_of_notMem (mem_sdiff.mp g).2,u],?_⟩
    calc
      _ ≤ reserve R c U T * (1-(1-c)*t/(V \ T).card) := by
        apply (mul_le_mul_iff_left₀ p).mp
        rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ p.ne']
        exact j
      _ ≤ reserve R c U T * (1-(1-c)*t/V.card) := by
        refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) n
        exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hi) (by positivity)) p r
      _ ≤ _ := by rw [pow_succ,← mul_assoc];exact mul_le_mul_of_nonneg_right m f

theorem rich (lo : 0 < c) (hi : c ≤ 1) (t0 : t ≤ V.card)
    (ne : 0 < V.card) (b : k ≤ V.card)
    (h : ∀ x ∈ U, t+k ≤ copies R V x)
    (cost : (U.card : ℚ) * (1-(1-c)*t/V.card)^k < c^m) :
    ∃ T ⊆ V, T.card = k ∧ ∀ x ∈ U, m < copies R T x := by
  obtain ⟨T,g,v,j⟩ := many R c lo.le hi t0 ne b h
  refine ⟨T,g,v,fun x l => ?_⟩
  by_contra! n
  have k := single_le_sum (s := U) (f := fun x => c ^ copies R T x)
    (fun _ _ => pow_nonneg lo.le _) l
  exact cost.not_ge ((pow_le_pow_of_le_one lo.le hi n).trans (k.trans j))

end Xinghan.StarBirth
