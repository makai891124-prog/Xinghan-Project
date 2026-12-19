import PrivateCover
open Finset
namespace Xinghan.Eight
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I S : Finset ℕ} {z : ℕ → K} {A : ℕ → Finset ℕ} {N : ℕ}

theorem affordable_two (T : Finset ℕ) (n : 3 < T.card)
    (h : ∀ B ⊆ T, (∏ a ∈ B, a) ≤ N) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ (a*b)^2 ≤ N := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp n
  have sub : ({a,b,c,d} : Finset ℕ) ⊆ T := by simp [insert_subset_iff,ha,hb,hc,hd]
  have hm : (a*b)*(c*d) ≤ N := by
    simpa [ab,ac,ad,bc,bd,cd,mul_assoc] using h _ sub
  rcases le_total (a*b) (c*d) with k|k
  · exact ⟨a,ha,b,hb,ab,by rw [sq];exact (Nat.mul_le_mul_left _ k).trans hm⟩
  exact ⟨c,hc,d,hd,cd,by rw [sq];exact (Nat.mul_le_mul_right _ k).trans hm⟩

structure Balance (N : ℕ) (I : Finset ℕ) (A : ℕ → Finset ℕ) (z : ℕ → K) : Prop where
  active : ∀ i ∈ I, (A i).Nonempty
  feasible : ∀ i ∈ I, ∀ B ⊆ A i, (∏ a ∈ B, a) ≤ N
  single : ∀ c, hitSum I z (fun p => c ∈ A p) = 0
  pair : ∀ a b, a ≠ b → (a*b)^2 ≤ N → hitSum I z (fun p => a ∈ A p ∧ b ∈ A p) = 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem negate (h : Balance N I A z) : Balance N I A (fun x => -z x) := by
  have g (P : ℕ → Prop) [DecidablePred P] (k : hitSum I z P = 0) :
      hitSum I (fun x => -z x) P = 0 := by
    apply Eq.trans _ (show -hitSum I z P = 0 by rw [k,neg_zero])
    unfold hitSum
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  exact ⟨h.active,h.feasible,fun a => g _ (h.single a),fun a b n c => g _ (h.pair a b n c)⟩

theorem negative_size (h : Balance N I A z) (o : Own I z A S) (size : I.card ≤ 7)
    {i : ℕ} (hi : i ∈ I) (hz : z i < 0) : (S ∩ A i).card ≤ 3 := by
  by_contra! m
  obtain ⟨a,ha,b,hb,ne,c⟩ := affordable_two _ m
    (fun B hb => h.feasible i hi B (hb.trans inter_subset_right))
  exact block_of_three o size (m.trans_le (card_le_card inter_subset_left))
    hi hz ha hb ne h.single (h.pair a b ne c)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem tally (S : Finset ℕ) (h : ∀ c, hitSum I z (fun p => c ∈ A p) = 0) :
    ∑ i ∈ I, ((S ∩ A i).card:K) * z i = 0 := by
  have row (i) : ((S ∩ A i).card:K) * z i = ∑ a ∈ S, if a ∈ A i then z i else 0 := by
    rw [← sum_filter,show S.filter (fun a => a ∈ A i) = S ∩ A i by ext; simp,
      sum_const,nsmul_eq_mul]
  simp_rw [row]
  rw [sum_comm]
  exact sum_eq_zero (fun a _ => h a)

theorem one_side (h : Balance N I A z) (size : I.card ≤ 7) :
    2*(∑ i ∈ I, z i) ≤ ∑ i ∈ I, |z i| := by
  obtain ⟨S,cover,own⟩ := choose_cover h.active z
  have row (i) (hi : i ∈ I) : 2*z i - |z i| ≤ ((S ∩ A i).card:K)*z i := by
    rcases lt_trichotomy (z i) 0 with hz|hz|hz
    · have n : ((S ∩ A i).card:K) ≤ 3 := by exact_mod_cast negative_size h own size hi hz
      rw [abs_of_neg hz]
      linarith [mul_le_mul_of_nonpos_right n hz.le]
    · simp [hz]
    · have n : (1:K) ≤ (S ∩ A i).card := by
        exact_mod_cast show 1 ≤ (S ∩ A i).card from card_pos.mpr (cover i hi hz)
      rw [abs_of_pos hz]
      linarith [mul_le_mul_of_nonneg_right n hz.le]
  have a := sum_le_sum row
  rw [sum_sub_distrib,← mul_sum,tally S h.single] at a
  exact sub_nonpos.mp a

theorem sharp_lower (h : Balance N I A z) (size : I.card ≤ 7) :
    4*(∑ i ∈ I, z i)^2 ≤ (I.card:K)*(∑ i ∈ I, (z i)^2) := by
  have a := one_side h size
  have b := one_side (negate h) size
  simp only [sum_neg_distrib,abs_neg] at b
  have t : |2*(∑ i ∈ I, z i)| ≤ ∑ i ∈ I, |z i| := abs_le.mpr ⟨by linarith,a⟩
  have u := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs,mul_pow] at u
  have g := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:K)) (fun i => |z i|)
  simp only [one_mul,sq_abs,one_pow,sum_const,nsmul_eq_mul,mul_one] at g
  norm_num at u
  exact u.trans g

theorem minimum (h : Balance N I A z) (hp : 0 < ∑ i ∈ I, (z i)^2)
    (h2 : 2*(∑ i ∈ I, (z i)^2) ≤ (∑ i ∈ I, z i)^2) : 8 ≤ I.card := by
  by_contra! hb
  have k : (I.card:K) ≤ 7 := by exact_mod_cast show I.card ≤ 7 by omega
  linarith [sharp_lower h (by omega),mul_le_mul_of_nonneg_right k hp.le]
end Xinghan.Eight
