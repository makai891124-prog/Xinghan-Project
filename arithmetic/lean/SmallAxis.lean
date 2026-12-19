import OptimalLock
namespace Xinghan.Lock
open Finset Twelve

def Tick (k e : ℕ) : Prop :=
  (k=1 ∧ e=0) ∨ (k=2 ∧ e≤1) ∨ (k=3 ∧ 1≤e ∧ e≤3) ∨ (k=4 ∧ 3≤e ∧ e≤6)

theorem grid {k e : ℕ} (h : Tick k e) :
    (7*level k e (3/7) (2/7))^2 = 9 ∨ (7*level k e (3/7) (2/7))^2 ≤ 1 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,u,h⟩|⟨rfl,u,h⟩
  · norm_num [level]
  all_goals interval_cases e <;> norm_num [level]

variable {I : Finset ℕ} {N : ℕ}

theorem coarse (hn : 0 < N) (sub : I ⊆ activeRows N 3) (size : I.card ≤ 11)
    (h : ∀ p ∈ I, Tick (Parity.lab N p).card (edges N (Parity.lab N p)).card) :
    ¬Forces N I := by
  intro force
  obtain ⟨w,hw,e⟩ := pointwise hn sub (3/7) (2/7) 0 ∅
  apply tight hn sub size force w hw
  intro p hp
  rw [e p hp]
  simpa [signal] using grid (h p hp)

theorem small_axis (hn : 0 < N) (sub : I ⊆ activeRows N 3)
    (size : I.card ≤ 11) (q : ℕ) (ne : q ≠ 1) (ok : priced N q)
    (many : 4 ≤ (I.filter (fun p => q ∣ N-p)).card)
    (w : ℕ →₀ ℚ) (hw : allowed N w)
    (h : ∀ p ∈ I, (residual N w p)^2 ≤ if q ∣ N-p then 1/16 else 1/4) :
    ¬Forces N I := by
  intro force
  let A := I.filter (fun p => q ∣ N-p)
  let J := I.filter (fun p => ¬ q ∣ N-p)
  have total : A.card + J.card = I.card := card_filter_add_card_filter_not _
  have s : (A.card:ℚ)+(J.card:ℚ) ≤ 11 := by exact_mod_cast total.le.trans size
  have a : 4 ≤ (A.card:ℚ) := by exact_mod_cast many
  let r := residual N w
  have t : (∑ p ∈ I, if q ∣ N-p then (1:ℚ)/16 else 1/4) =
      (A.card:ℚ)/16 + (J.card:ℚ)/4 := by
    rw [← sum_filter_add_sum_filter_not I (fun p => q ∣ N-p)]
    rw [sum_congr rfl (g:=fun _ => (1:ℚ)/16) (fun p hp => ite_eq_left (mem_filter.mp hp).2),
      sum_congr (s₁:=J) rfl (g:=fun _ => (1:ℚ)/4) (fun p hp => ite_eq_right (mem_filter.mp hp).2),
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    change (A.card:ℚ)*(1/16)+(J.card:ℚ)*(1/4) = _
    ring
  have lower : 2 ≤ ∑ p ∈ I, r p ^ 2 := force w hw
  have upper : (∑ p ∈ I, r p ^ 2) ≤ _ := sum_le_sum h
  have first : (∑ p ∈ I, r p ^ 2) = 2 := by linarith
  have bound : J.card = 7 := by
    have g : (J.card:ℚ) = 7 := by linarith
    exact_mod_cast g
  have all := (sum_eq_sum_iff_of_le h).mp (upper.antisymm (by linarith))
  have odd : ∑ p ∈ J, r p ≠ 2 := by
    apply half_odd _ _ bound
    intro i hi
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    have g : r i ^ 2 = (1/2:ℚ)^2 := by
      change (residual N w i)^2 = _
      rw [all _ hi,ite_eq_right ho]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp g with g|g
    · exact Or.inr g
    · exact Or.inl (by rw [g];norm_num)
  obtain ⟨u,hu,o⟩ := Eight.optimal_rows hn sub
  let z := residual N u
  have norm : (∑ p ∈ I, z p ^ 2) = ∑ p ∈ I, z p := by
    have ho := o u hu
    simp only [mul_sub,mul_one,← sq,sum_sub_distrib] at ho
    exact sub_eq_zero.mp ho
  have dot : (∑ p ∈ I, z p * r p) = ∑ p ∈ I, z p := by
    have ho := o w hw
    simp only [mul_sub,mul_one,sum_sub_distrib] at ho
    exact sub_eq_zero.mp ho
  have zl : 2 ≤ ∑ p ∈ I, z p ^ 2 := force u hu
  have d : ∑ p ∈ I, (r p-z p)^2 ≤ 0 := by
    have e (p : ℕ) : (r p-z p)^2 = (r p)^2 + (z p)^2 - 2*(z p*r p) := by ring
    simp_rw [e]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
    linarith
  have eq : ∀ p ∈ I, r p = z p := by
    intro p hp
    have g := (single_le_sum (f:=fun i => (r i-z i)^2) (fun i _ => sq_nonneg _) hp).trans d
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm g (sq_nonneg _)))
  have f : ∑ p ∈ A, z p = 0 := (columns hn sub _).mp o q ne ok
  have g : (∑ p ∈ A, z p) + (∑ p ∈ J, z p) = ∑ p ∈ I, z p :=
    sum_filter_add_sum_filter_not _ _ _
  rw [sum_congr rfl (g:=fun p => z p ^ 2) (fun p hp => by rw [eq p hp])] at first
  apply odd
  rw [sum_congr rfl (g:=z) (fun p hp => eq p (mem_filter.mp hp).1)]
  linarith

end Xinghan.Lock
