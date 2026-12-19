import SplitGate
namespace Xinghan.Voltage
open Finset Parity Mixed
variable {N j k : ℕ} {w : ℕ →₀ ℚ}

def connected (D : Diagram N j k) (C : ℚ) :=
  robust D.arcs D.start D.finish (0,true) (0,false) C

theorem cut_bound {D : Diagram N j k} {C : ℚ} (hc : 0 ≤ C) (h : connected D C)
    (hw : allowed N w) :
    C ≤ (2*(k:ℚ)+1)*2*energy N D.R w := by
  have hs : D.voltage w (0,true) = 1 := by simp [Diagram.voltage,D.origin,empty_value hw]
  have ht : D.voltage w (0,false) = 0 := by simp [Diagram.voltage,D.origin,empty_value hw]
  have hv := bound h hc _ hs ht
  rw [D.identity hw] at hv
  simp only [Diagram.Side,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hv
  linarith

theorem blocks {D : Diagram N j k} (h : connected D (4*(2*(k:ℚ)+1))) :
    ∀ w, allowed N w → 2 ≤ energy N (activeRows N j) w := by
  intro w hw
  have hh := cut_bound (by positivity) h hw
  have hsub : energy N D.R w ≤ energy N (activeRows N j) w :=
    sum_le_sum_of_subset_of_nonneg D.live fun _ _ _ => sq_nonneg _
  refine le_trans ?_ hsub
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (2*k+1)*2 by positivity)
  linarith

theorem lost_cut (D : Diagram N j k) (hw : allowed N w)
    (he : energy N (activeRows N j) w < 2) :
    ∃ U : Diagram.Side k → Prop, U (0,true) ∧ ¬ U (0,false) ∧
      (boundary D.arcs D.start D.finish U).card < 4*(2*k+1) := by
  by_contra! h
  have hx : connected D (4*(2*(k:ℚ)+1)) :=
    fun U a b => by exact_mod_cast h U a b
  exact he.not_ge (blocks hx w hw)

theorem window_target
    (hall : ∃ j : ℕ, 3 ≤ j ∧ ∃ K : ℕ, ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m →
      4 ∣ 2*m → Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) →
      (∃ r, PrimeStep.Fall m r ∧ 2*m ≤ j*(m-r)) ∨
      ∃ k, ∃ D : Diagram (2*m) j k, connected D (4*(2*(k:ℚ)+1))) : ¬ Prepared := by
  obtain ⟨j,hj,K,hK⟩ := hall
  rw [frontier]
  refine ⟨j,hj,K,fun m hm hk hs hd hr hg => ?_⟩
  rcases hK m hm hk hs hd hr hg with hp | ⟨k,D,hD⟩
  · exact Or.inl hp
  · exact Or.inr ((Parity.complete (2*m) j (by omega)).mpr (blocks hD))

end Xinghan.Voltage
