import MixRemainder

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


def active (w : D → ℚ) : Finset D := Finset.univ.filter (fun x => 0 < w x)

lemma Step.progress (t : Step L w u a) (q : UnitLoad L u) :
    (active (remainder w u a)).card < (active w).card ∨ Tight L (remainder w u a) := by
  rcases t.stop with ⟨x,h,e⟩|⟨S,o,e⟩
  · left
    apply Finset.card_lt_card
    constructor
    · intro y hy
      have k := (Finset.mem_filter.mp hy).2
      have d := mul_pos (sub_pos.mpr t.lt) k
      rw [t.split_eq] at d
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (mul_nonneg t.pos.le (q.nn y)) (sub_pos.mp d)⟩
    intro b
    have k := (Finset.mem_filter.mp (b (show x ∈ active w from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2
    change 0 < remainder w u a x at k
    simp [remainder,e] at k
  right
  refine ⟨S,o,?_⟩
  apply mul_left_cancel₀ (sub_pos.mpr t.lt).ne'
  rw [t.edge_cut]
  linarith only [e]

variable [Fintype V]

theorem from_tight (p : Feasible L w)
    (small : ∀ v : D → ℚ, Feasible L v → Tight L v → Mixed L v) : Mixed L w := by
  suffices ∀ k : ℕ, ∀ v : D → ℚ, (active v).card ≤ k → Feasible L v → Mixed L v from
    this _ w le_rfl p
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v b f
    by_cases n : Tight L v
    · exact small _ f n
    obtain ⟨u,g,t⟩ := supported f
    by_cases d : v = u
    · rw [d]
      exact g.mixed
    obtain ⟨a,e⟩ := find_step f n g t d
    apply Mixed.take_out _ g e.pos.le e.lt e.blend
    have r := e.feasible f g.toUnitLoad
    rcases e.progress g.toUnitLoad with l|z
    · exact ih _ (lt_of_lt_of_le l b) _ le_rfl r
    exact small _ r z

end Marginal

end Xinghan.Plane
