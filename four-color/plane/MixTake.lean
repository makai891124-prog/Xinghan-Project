import MixSingle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


theorem Mixed.take_out (m : Mixed L v) (h : Integral L u) (lo : 0 ≤ a) (hi : a < 1)
    (e : ∀ x, w x = a * u x + (1 - a) * v x) : Mixed L w := by
  obtain ⟨I,f,p,A,m⟩ := m
  let q : Unit ⊕ I → ℚ := Sum.elim (fun _ => a) (fun i => (1 - a) * p i)
  let B : Unit ⊕ I → D → ℚ := Sum.elim (fun _ => u) A
  refine ⟨Unit ⊕ I,inferInstance,q,B,?_,?_,?_,?_⟩
  · rintro (_ | i)
    · exact lo
    exact mul_nonneg (sub_nonneg.mpr hi.le) (m.nn i)
  · rw [Fintype.sum_sum_type]
    simp only [q,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,← Finset.mul_sum,m.norm]
    ring
  · rintro (_ | i) d
    · exact h
    exact m.valid i (fun z => d (show (1-a)*p i = 0 by rw [z,mul_zero]))
  intro x
  rw [Fintype.sum_sum_type]
  simp only [q,B,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,mul_assoc,← Finset.mul_sum,
    m.mean,e x]

theorem less_somewhere (p : UnitLoad L w) (q : UnitLoad L u) (d : w ≠ u) :
    ∃ x, w x < u x := by
  by_contra h
  have l (x : D) : u x ≤ w x := le_of_not_gt (not_exists.mp h x)
  apply d
  funext x
  apply le_antisymm _ (l x)
  apply le_of_not_gt
  intro lt
  have t : mass L u (L.src x) < mass L w (L.src x) := by
    apply Finset.sum_lt_sum
    · intro y _
      split
      · exact l _
      exact le_rfl
    exact ⟨x,Finset.mem_univ _,by simpa using lt⟩
  rw [p.vertex,q.vertex] at t
  exact lt_irrefl _ t

end Marginal

end Xinghan.Plane
