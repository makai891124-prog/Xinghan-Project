import JointRowsTransfer

namespace Xinghan.JointRows
open Finset

def pairFloor (N h k : ℕ) (Q P : Finset ℕ) :=
  h * k.choose 2 - deficit N h Q P

def tripleFloor (N m k : ℕ) (Q T : Finset ℕ) :=
  T.card - (k*m + excess N m Q T)

variable {N j : ℕ} {Q P T : Finset ℕ} {w : ℕ →₀ ℚ}

/-- The same k governs both layers for all truncations. Hence it suffices
to check at most |Q|+1 choices of k, even if there are many more possible
label colorings. This retains both contributions to the energy. -/
theorem joint_envelope (hp : layer N j 2 Q P) (ht : layer N j 3 Q T)
    (hw : allowed N w) (c : ℚ) (hl : 1 ≤ 3*c) (hu : 2*c ≤ 1) :
    ∃ k ≤ Q.card, ∀ h m : ℕ,
      (pairFloor N h k Q P : ℚ) * (1-2*c)^2 +
      (tripleFloor N m k Q T : ℚ) * (3*c-1)^2 ≤ energy N (activeRows N j) w := by
  obtain ⟨U,hU,he⟩ := partition_bound hp ht hw hl hu
  refine ⟨U.card,card_le_card hU,fun h m => le_trans ?_ he⟩
  have hi := internal_bound N h P hU
  have ho := trimming N m T hU
  have ha : pairFloor N h U.card Q P ≤ (inside N P U).card := by
    unfold pairFloor
    omega
  have hb : tripleFloor N m U.card Q T ≤ (outside N T U).card := by
    unfold tripleFloor
    omega
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (sq_nonneg _))

/-- A certificate with an arbitrary pair/triple tradeoff. The choice of
cutoffs h,m may depend on k, but c and the row populations must not. -/
def envelope (N j : ℕ) (L : ℚ) : Prop :=
  ∃ Q P T : Finset ℕ, band N Q ∧ represented N j 2 Q P ∧ represented N j 3 Q T ∧
    ∃ c : ℚ, 1 ≤ 3*c ∧ 2*c ≤ 1 ∧ ∀ k ≤ Q.card, ∃ h m : ℕ,
      L ≤ (pairFloor N h k Q P : ℚ) * (1-2*c)^2 +
        (tripleFloor N m k Q T : ℚ) * (3*c-1)^2

theorem envelope_bound {L : ℚ} (H : envelope N j L) (hw : allowed N w) :
    L ≤ energy N (activeRows N j) w := by
  obtain ⟨Q,P,T,hQ,hP,hT,c,hl,hu,h⟩ := H
  obtain ⟨k,hk,he⟩ := joint_envelope (to_layer hQ (by decide) hP)
    (to_layer hQ (by decide) hT) hw c hl hu
  obtain ⟨a,b,hab⟩ := h k hk
  exact hab.trans (he a b)

theorem refute_envelope (j K : ℕ) (hj : 3 ≤ j)
    (hs : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → envelope (2*m) j 2) :
    ¬ Prepared := by
  refine Parity.frontier.mpr ⟨j,hj,K,fun m hm hk hn h4 hs' hg => ?_⟩
  by_cases hf : shortFalls m j
  · exact Or.inr ((Parity.complete _ _ (by omega)).mpr
      fun _ hw => envelope_bound (hs m hm hk hn h4 hs' hg hf) hw)
  · unfold shortFalls at hf
    push Not at hf
    exact Or.inl hf

end Xinghan.JointRows
