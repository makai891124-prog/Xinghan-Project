import MinimumTwelve
namespace Xinghan.Twelve
open Finset Parity
variable {N : ℕ} {I : Finset ℕ}

theorem needs_top (hn : 27 < N) (h : Evidence N I) (size : I.card = 12) :
    ∃ p ∈ I, top N p := by
  by_contra! bad
  obtain ⟨w,hw,eq⟩ := plain (by omega : 0 < N) h.1 (2/5) (1/3)
  have cap (p : ℕ) (hp : p ∈ I) : (signal N p (2/5) (1/3))^2 ≤ 4/25 := by
    have a := (price (profile hn (h.1 hp) (h.2.1 p hp))).1
    have b := bad p hp
    unfold top at b
    simpa only [signal,capA,ite_eq_right b,add_zero] using a
  have t := (h.2.2 w hw).trans (eq.le.trans (sum_le_sum cap))
  norm_num [size] at t

theorem six_edges {p : ℕ} (hn : 27 < N) (hp : p ∈ activeRows N 3)
    (he : Even N p) (h : top N p) :
    (lab N p).card = 4 ∧ (edges N (lab N p)) = (lab N p).powersetCard 2 ∧
    ∏ q ∈ lab N p, q = N-p := by
  have P := profile hn hp he
  unfold top at h
  have hc : (lab N p).card = 4 := by unfold Profile at P; omega
  have e := eq_of_subset_of_card_le
    (show lab N p ⊆ (N-p).primeFactors from filter_subset _ _) (by have := he.2; omega)
  refine ⟨hc, eq_of_subset_of_card_le (filter_subset _ _) ?_, ?_⟩
  · rw [card_powersetCard,hc,h]
    decide
  · rw [e,Nat.prod_primeFactors_of_squarefree he.1]

end Xinghan.Twelve

