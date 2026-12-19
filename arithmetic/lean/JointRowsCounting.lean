import JointRowsEnvelope

namespace Xinghan.JointRows
open Finset Xinghan.Uniform

/-- Number of unobserved label sets among all d-subsets of Q.
An observed pair counts only once, however many prime witnesses it has. -/
def missingSets (N d : ℕ) (Q R : Finset ℕ) :=
  Q.card.choose d - (R.image (label N)).card

variable {N j d : ℕ} {Q R P T : Finset ℕ} {w : ℕ →₀ ℚ}

/-- No degree or codegree constraints: project to distinct d-sets. -/
theorem contained_count (hr : layer N j d Q R) {U : Finset ℕ} (hs : U ⊆ Q) :
    U.card.choose d ≤ missingSets N d Q R + (inside N R U).card := by
  let A := R.image (label N)
  let D := U.powersetCard d
  have hsub : A ∪ D ⊆ Q.powersetCard d := by
    intro X hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr (hr.2 p hp)
    · exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans hs,(mem_powersetCard.mp h).2⟩
  have hcap : A ∩ D ⊆ (inside N R U).image (label N) := by
    intro X hx
    obtain ⟨ha,hd⟩ := mem_inter.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,(mem_powersetCard.mp hd).1⟩)
  have hle := (card_le_card hcap).trans card_image_le
  have hun := card_le_card hsub
  rw [card_powersetCard] at hun
  have he := card_union_add_card_inter A D
  have hd : D.card = U.card.choose d := card_powersetCard _ _
  change U.card.choose d ≤ Q.card.choose d - A.card + _
  omega

theorem bare_bound (hp : layer N j 2 Q P) (ht : layer N j 3 Q T) (hw : allowed N w) :
    ∃ k ≤ Q.card, ((k.choose 2 - missingSets N 2 Q P +
      ((Q.card-k).choose 3 - missingSets N 3 Q T) : ℕ) : ℚ) ≤
      25 * energy N (activeRows N j) w := by
  obtain ⟨U,hU,he⟩ := partition_bound hp ht hw (c:=2/5) (by norm_num) (by norm_num)
  have h₁ := contained_count hp hU
  have h₂ := contained_count ht (show Q \ U ⊆ Q from sdiff_subset)
  rw [card_sdiff_of_subset hU] at h₂
  have hsub : inside N T (Q \ U) ⊆ outside N T U := by
    intro p h
    obtain ⟨hp,hl⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hp,disjoint_left.mpr fun q hq => (mem_sdiff.mp (hl hq)).2⟩
  have hh := card_le_card hsub
  have hb : U.card.choose 2 - missingSets N 2 Q P +
      ((Q.card-U.card).choose 3 - missingSets N 3 Q T) ≤
      (inside N P U).card + (outside N T U).card := by omega
  refine ⟨U.card,card_le_card hU,(Nat.cast_le (α:=ℚ)).mpr hb |>.trans ?_⟩
  rw [Nat.cast_add]
  linarith only [he]

/-- A sufficient condition requiring only the two cardinalities of
distinct observed label sets (and the size of the chosen prime band). -/
def two_counts (N j B : ℕ) : Prop :=
  ∃ Q P T : Finset ℕ, band N Q ∧ represented N j 2 Q P ∧ represented N j 3 Q T ∧
    ∃ k : ℕ, missingSets N 2 Q P + B ≤ (k+1).choose 2 ∧
      missingSets N 3 Q T + B ≤ (Q.card-k).choose 3

theorem counts_bound {B : ℕ} (hc : two_counts N j B) (hw : allowed N w) :
    (B:ℚ) ≤ 25 * energy N (activeRows N j) w := by
  obtain ⟨Q,P,T,hQ,hP,hT,k,ha,hb⟩ := hc
  obtain ⟨l,_,he⟩ := bare_bound (to_layer hQ (by decide) hP) (to_layer hQ (by decide) hT) hw
  refine le_trans (Nat.cast_le.mpr ?_) he
  rcases le_or_gt l k with h | h
  · have := hb.trans (Nat.choose_le_choose 3 (Nat.sub_le_sub_left h Q.card))
    omega
  · have := ha.trans (Nat.choose_le_choose 2 h)
    omega

theorem refute_counts (j K : ℕ) (hj : 3 ≤ j)
    (hs : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → two_counts (2*m) j 50) :
    ¬ Prepared := by
  refine Parity.frontier.mpr ⟨j,hj,K,fun m hm hk hn h4 hs' hg => ?_⟩
  by_cases hf : shortFalls m j
  · refine Or.inr ((Parity.complete _ _ (by omega)).mpr fun w hw => ?_)
    have he := counts_bound (hs m hm hk hn h4 hs' hg hf) hw
    norm_num at he
    linarith
  · unfold shortFalls at hf
    push Not at hf
    exact Or.inl hf

end Xinghan.JointRows
