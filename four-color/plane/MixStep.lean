import MixProper

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


def bound (L : Network D V) (w u : D → ℚ) : D ⊕ Set V → ℚ
  | .inl x => if 0 < u x then w x / u x else 1
  | .inr S => if Proper S ∧ 1 < cut L u S then
      (cut L w S - 1) / (cut L u S - 1) else 1

structure Step (L : Network D V) (w u : D → ℚ) (a : ℚ) : Prop where
  pos : 0 < a
  lt : a < 1
  safe : ∀ x, a * u x ≤ w x
  room : ∀ S, Proper S → a * (cut L u S - 1) ≤ cut L w S - 1
  stop : (∃ x, 0 < w x ∧ a * u x = w x) ∨
      ∃ S, Proper S ∧ a * (cut L u S - 1) = cut L w S - 1

variable [Fintype V]

omit [Fintype V] in
lemma bound_pos (p : Feasible L w) (n : ¬ Tight L w) (t : Uses w u)
    (z : D ⊕ Set V) : 0 < bound L w u z := by
  cases z with
  | inl x =>
    rw [bound]
    split
    next d => exact div_pos (t x d.ne') d
    exact zero_lt_one
  | inr S =>
    rw [bound]
    split
    next d => exact div_pos (sub_pos.mpr (slack p n d.1)) (sub_pos.mpr d.2)
    exact zero_lt_one

theorem find_step (p : Feasible L w) (n : ¬ Tight L w)
    (q : Integral L u) (t : Uses w u) (d : w ≠ u) : ∃ a, Step L w u a := by
  obtain ⟨x,j⟩ := less_somewhere p.toUnitLoad q.toUnitLoad d
  obtain ⟨z,_,g⟩ := Finset.exists_min_image Finset.univ (bound L w u)
    ⟨.inl x,Finset.mem_univ _⟩
  let a := bound L w u z
  have b (y) : a ≤ bound L w u y := g y (Finset.mem_univ _)
  have r := bound_pos p n t z
  have c : a < 1 := by
    apply lt_of_le_of_lt (b (.inl x))
    have l := lt_of_le_of_lt (p.nn x) j
    rw [bound,ite_eq_left l,div_lt_iff₀ l,one_mul]
    exact j
  refine ⟨a,r,c,?_,?_,?_⟩
  · intro y
    by_cases f : 0 < u y
    · have l := b (.inl y)
      rw [bound,ite_eq_left f] at l
      exact (le_div_iff₀ f).mp l
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos r.le (le_of_not_gt f)) (p.nn _)
  · intro S l
    by_cases f : 1 < cut L u S
    · have k := b (.inr S)
      rw [bound,ite_eq_left (And.intro l f)] at k
      exact (le_div_iff₀ (sub_pos.mpr f)).mp k
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos r.le (sub_nonpos.mpr (le_of_not_gt f)))
      (sub_nonneg.mpr (p.lower S l.1))
  unfold a at c ⊢
  cases z with
  | inl y =>
    rw [bound] at c ⊢
    split at c
    next e =>
      exact Or.inl ⟨y,t y e.ne',by rw [ite_eq_left e,div_mul_cancel₀ _ e.ne']⟩
    exact False.elim ((lt_irrefl _) c)
  | inr S =>
    rw [bound] at c ⊢
    split at c
    next e =>
      exact Or.inr ⟨S,e.1,by rw [ite_eq_left e,div_mul_cancel₀ _ (sub_pos.mpr e.2).ne']⟩
    exact False.elim ((lt_irrefl _) c)

end Marginal

end Xinghan.Plane
