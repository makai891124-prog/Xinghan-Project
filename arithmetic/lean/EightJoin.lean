import SelectedResidual
import UniformEnergy

namespace Xinghan.FourRows
open Xinghan.Uniform Finset

structure Star (N j : ℕ) where
  p : ℕ
  f : ℕ → ℕ
  hp : p ∈ activeRows N j
  three : (label N p).card = 3
  expensive : ∀ a ∈ label N p, ∀ b ∈ label N p, a ≠ b → N < (a*b)^2
  rows : ∀ q ∈ label N p, f q ∈ activeRows N j
  single : ∀ q ∈ label N p, label N (f q) = {q}

variable {N j : ℕ}

def block (a : Star N j) := insert a.p ((label N a.p).image a.f)

theorem inj (a : Star N j) : Set.InjOn a.f (label N a.p) := by
  intro x hx y hy h
  have he := congrArg (label N) h
  rw [a.single x hx,a.single y hy] at he
  exact singleton_inj.mp he

theorem outside (a : Star N j) : a.p ∉ (label N a.p).image a.f := by
  intro h
  obtain ⟨x,hx,hp⟩ := mem_image.mp h
  have he := a.single x hx
  rw [hp] at he
  have ht := a.three
  rw [he, card_singleton] at ht
  omega

theorem four (a : Star N j) : (block a).card = 4 := by
  rw [block,card_insert_of_notMem (outside a),card_image_of_injOn (inj a),a.three]

theorem selection (a : Star N j) : block a ⊆ activeRows N j := by
  intro x hx
  rcases mem_insert.mp hx with h | h
  · exact h.symm ▸ a.hp
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact a.rows _ hq

theorem solo (a : Star N j) {q : ℕ} (hq : q ∈ label N a.p)
    (w : ℕ →₀ ℚ) (hw : allowed N w) : residual N w (a.f q) = 1 + w q := by
  have h : ∀ x ∈ label N (a.f q), ∀ y ∈ label N (a.f q), x ≠ y → N < (x*y)^2 := by
    rw [a.single q hq]
    simp
  rw [residual,thinRow _ _ (activeNZ _ _ _ (a.rows q hq)) w hw.1 hw.2 h]
  change 1 + ∑ x ∈ label N (a.f q), w x = _
  rw [a.single q hq,sum_singleton]

theorem signed (a : Star N j) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (∑ q ∈ label N a.p, residual N w (a.f q)) - residual N w a.p = 2 := by
  rw [sum_congr rfl (fun q hq => solo a hq w hw),sum_add_distrib,
    sum_const,a.three,residual,thinRow _ _ (activeNZ _ _ _ a.hp) w hw.1 hw.2 a.expensive]
  change (3:ℕ) • (1:ℚ) + _ - (1 + ∑ x ∈ label N a.p, w x) = 2
  norm_num

theorem cost (a : Star N j) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    1 ≤ energy N (block a) w := by
  have h := sum_mul_sq_le_sq_mul_sq (label N a.p) (fun _ => (1:ℚ))
    (fun q => residual N w (a.f q))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, a.three, Nat.cast_ofNat, mul_one] at h
  unfold energy
  rw [block, sum_insert (outside a), sum_image (inj a)]
  change 1 ≤ (residual N w a.p)^2 + ∑ q ∈ label N a.p, (residual N w (a.f q))^2
  have hh := signed a w hw
  have ht : (∑ q ∈ label N a.p, residual N w (a.f q)) = 2 + residual N w a.p :=
    sub_eq_iff_eq_add.mp hh
  rw [ht] at h
  nlinarith only [h, sq_nonneg (2 * residual N w a.p + 1)]

theorem minimum_eight (a c : Star N j) (hd : Disjoint (block a) (block c)) (hn : 0 < N) :
    (∃ I ⊆ activeRows N j, I.card = 8 ∧ ∀ w, allowed N w → 2 ≤ energy N I w) ∧
    (∀ I ⊆ activeRows N j, I.card ≤ 7 → ∃ w, allowed N w ∧ energy N I w < 2) := by
  constructor
  · refine ⟨block a ∪ block c, union_subset (selection a) (selection c), ?_, ?_⟩
    · rw [card_union_of_disjoint hd, four, four]
    intro w hw
    have he : energy N (block a ∪ block c) w = energy N (block a) w + energy N (block c) w := by
      unfold energy
      rw [sum_union hd]
    rw [he]
    linarith only [cost a w hw, cost c w hw]
  · exact fun _ sub size => Eight.seven_fail hn sub size
end Xinghan.FourRows
