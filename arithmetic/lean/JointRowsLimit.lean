import JointRowsCounting

namespace Xinghan.JointRows
open Finset Xinghan.Uniform Filter Asymptotics

theorem triple_loss_count (L k : ℕ) :
    L.choose 3 ≤ (L-k).choose 3 + k*L^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < L
    · have he : L-k = (L-(k+1))+1 := by omega
      have hf : (L-(k+1)).choose 2 ≤ L^2 := by
        apply (Nat.choose_le_choose 2 (Nat.sub_le _ _)).trans
        rw [Nat.choose_two_right,pow_two]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      rw [he,Nat.choose_succ_succ' _ 2,show 2+1 = (3:ℕ) by decide] at ih
      rw [Nat.succ_mul]
      omega
    · rw [Nat.succ_mul]
      rw [show L-k = 0 by omega] at ih
      rw [show L-k.succ = 0 by omega]
      omega

/-- A nonoptimal integral threshold convenient for taking limits. -/
def scale (B : ℕ) := 4*B + 4 + 2*(B+1)^2

theorem cutoff (M B : ℕ) :
    ∃ k : ℕ, M+B ≤ (k+1).choose 2 ∧ (k+B)^2 ≤ scale B * (M+1) := by
  let s := Nat.sqrt (2*(M+B))
  refine ⟨s+1,?_,?_⟩
  · have h : 2*(M+B) < (s+1)^2 := Nat.lt_succ_sqrt' _
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith only [h,Nat.zero_le s]
  · have h : s^2 ≤ 2*(M+B) := Nat.sqrt_le' _
    calc
      _ ≤ 2*s^2 + 2*(B+1)^2 := by nlinarith only [sq_nonneg ((s:ℤ)-(B+1))]
      _ ≤ 4*(M+B) + 2*(B+1)^2 := by omega
      _ ≤ scale B * (M+1) := by
        rw [mul_add (scale B) M 1,mul_one]
        have h₁ : 4*M ≤ scale B * M :=
          Nat.mul_le_mul_right M (by unfold scale; omega)
        unfold scale at h₁ ⊢
        omega

def distinct (N : ℕ) (T : Finset ℕ) := (T.image (label N)).card

theorem count_threshold {N j B : ℕ} {Q P T : Finset ℕ}
    (hQ : band N Q) (hP : represented N j 2 Q P) (hT : represented N j 3 Q T)
    (hne : 0 < Q.card)
    (h : scale B * ((missingSets N 2 Q P + 1)*Q.card^4) ≤ (distinct N T)^2) :
    two_counts N j B := by
  obtain ⟨k,hk,hs⟩ := cutoff (missingSets N 2 Q P) B
  refine ⟨Q,P,T,hQ,hP,hT,k,hk,?_⟩
  have ht : (k+B)*Q.card^2 ≤ distinct N T := by
    by_contra! hb
    apply (Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)).not_ge
    rw [mul_pow,← pow_mul]
    exact (Nat.mul_le_mul_right _ hs).trans (by rw [Nat.mul_assoc]; exact h)
  have hlow : B ≤ B * Q.card^2 :=
    Nat.le_mul_of_pos_right B (by positivity)
  have hsize : distinct N T ≤ Q.card.choose 3 := by
    rw [← card_powersetCard]
    apply card_le_card
    intro X hX
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hX
    exact mem_powersetCard.mpr ((to_layer hQ (by decide) hT).2 p hp)
  have hc := triple_loss_count Q.card k
  change Q.card.choose 3 - distinct N T + B ≤ _
  rw [add_mul] at ht
  omega

/-- Both asymptotic inputs are expressed without dividing by a count.
They are L^2=o(t) and ML^4=o(t^2), where Q has L labels, t different
triple labels are observed, and M pairs have no witness. -/
def sparse_holes (L M t : ℕ → ℕ) : Prop :=
  ((fun i => (L i : ℝ)^2) =o[atTop] fun i => (t i : ℝ)) ∧
  ((fun i => (M i : ℝ)*(L i : ℝ)^4) =o[atTop] fun i => (t i : ℝ)^2)

theorem combined {L M t : ℕ → ℕ} (h : sparse_holes L M t) :
    (fun i => (((M i+1)*(L i)^4 : ℕ) : ℝ)) =o[atTop] fun i => (↑((t i)^2) : ℝ) := by
  have hp := h.1.pow (by decide : 0 < 2)
  have h' := h.2.add hp
  have hpow (r : ℝ) : (r^2)^2 = r^4 := by ring
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,add_mul,one_mul,hpow] using h'

theorem dominates {L M t : ℕ → ℕ} (h : sparse_holes L M t) (B : ℕ) :
    ∀ᶠ i in atTop, scale B * ((M i+1)*(L i)^4) ≤ (t i)^2 := by
  have hp : 0 < (scale B : ℝ) := by unfold scale; positivity
  filter_upwards [(combined h).bound (one_div_pos.mpr hp)] with i hi
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hi
  rw [one_div,inv_mul_eq_div] at hi
  have he := (le_div_iff₀ hp).mp hi
  rw [mul_comm] at he
  exact_mod_cast he

def supplied (n : ℕ → ℕ) (j : ℕ) : Prop :=
  ∃ Q P T : ℕ → Finset ℕ,
    (∀ᶠ i in atTop, 0 < (Q i).card ∧ band (n i) (Q i) ∧
      represented (n i) j 2 (Q i) (P i) ∧ represented (n i) j 3 (Q i) (T i)) ∧
    sparse_holes (fun i => (Q i).card)
      (fun i => missingSets (n i) 2 (Q i) (P i)) (fun i => distinct (n i) (T i))

theorem eventual_counts {n : ℕ → ℕ} {j : ℕ} (hs : supplied n j) (B : ℕ) :
    ∀ᶠ i in atTop, two_counts (n i) j B := by
  obtain ⟨Q,P,T,hrows,h⟩ := hs
  filter_upwards [hrows,dominates h B] with i hi he
  exact count_threshold hi.2.1 hi.2.2.1 hi.2.2.2 hi.1 he

theorem growth {n : ℕ → ℕ} {j : ℕ} (hs : supplied n j) (f : ℕ → ℕ →₀ ℚ)
    (hw : ∀ᶠ i in atTop, allowed (n i) (f i)) :
    Tendsto (fun i => energy (n i) (activeRows (n i) j) (f i)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨B,hB⟩ := exists_nat_gt (25*b)
  filter_upwards [eventual_counts hs B,hw] with i hc hi
  have h := counts_bound hc hi
  linarith

def eligible (j m : ℕ) : Prop :=
  2 < m ∧ j^3 < 2*m ∧ 4 ∣ 2*m ∧ Real.exp 10 < ((2*m:ℕ):ℝ) ∧
    LocalGRH (2*m) ∧ shortFalls m j

/-- It suffices that each sequence of eligible windows escaping to infinity
has a subsequence meeting the two little-o bounds. There is no statement
here that either of these prime-distribution estimates is known. -/
theorem refute_limit (j : ℕ) (hj : 3 ≤ j)
    (hs : ∀ m : ℕ → ℕ, Tendsto m atTop atTop → (∀ i, eligible j (m i)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ supplied (fun i => 2*m (φ i)) j) :
    ¬ Prepared := by
  intro h
  have counter := jointReduction.mp h j hj
  let m := fun i => Classical.choose (counter i)
  have hm (i : ℕ) : eligible j (m i) ∧ i ≤ 2*m i ∧ ratioSafe (2*m i) j := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := Classical.choose_spec (counter i)
    exact ⟨⟨h₁,h₃,h₄,h₅,h₆,h₇⟩,h₂,h₈⟩
  have ht : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with i hi
    have := (hm i).2.1
    omega
  obtain ⟨φ,_,hs'⟩ := hs m ht (fun i => (hm i).1)
  obtain ⟨i,hi⟩ := (eventual_counts hs' 50).exists
  have hn : 0 < 2*m (φ i) := by have := (hm (φ i)).1.1; omega
  apply (Parity.obstruction_iff _ _ hn).mp _ (hm (φ i)).2.2
  refine (Parity.complete _ _ hn).mpr fun w hw => ?_
  have he := counts_bound hi hw
  norm_num at he
  linarith

end Xinghan.JointRows
