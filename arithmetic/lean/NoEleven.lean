import TwelveCut

namespace Xinghan.Twelve
open Finset Parity

theorem eleven (N : ℕ) (hn : 27 < N) (I : Finset ℕ)
    (sub : I ⊆ activeRows N 3) (he : ∀ p ∈ I, Even N p)
    (size : I.card ≤ 11) : ∃ w, allowed N w ∧ energy N I w < 2 := by
  by_contra! h
  have force : Forces N I := h
  obtain ⟨hc,cost,each⟩ := corner hn sub he size force
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (I.filter (top N)).card)
  obtain ⟨inI,e⟩ := mem_filter.mp ha
  unfold top at e
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (edges N (lab N a)).card by omega)
  let J := I.filter (fun p => B ∈ edges N (lab N p))
  have positive : 0 < (J.filter (top N)).card := card_pos.mpr
    ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨inI,hB⟩,e⟩⟩
  have bound : (J.filter (top N)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (show J ⊆ I from filter_subset _ _))).trans hc.le
  have g := stationary (by omega) sub force _ _ cost B
  have t : (∑ p ∈ J, ((if top N p then (7:ℚ)/9 else 0) - 4/9)) = 0 := by
    refine Eq.trans (sum_congr rfl ?_) g
    intro p hp
    obtain ⟨hi,b⟩ := mem_filter.mp hp
    rw [each p hi ⟨B,b⟩]
    split <;> norm_num
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at t
  have z : 7*((J.filter (top N)).card:ℚ) = 4*(J.card:ℚ) := by linarith
  have q : 7*(J.filter (top N)).card = 4*J.card := by exact_mod_cast z
  omega

end Xinghan.Twelve
