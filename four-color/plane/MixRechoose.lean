import MixRigid

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


variable {a b : ℚ}

variable {S T : Set (Site G)}

variable {d m : ℕ}

def Advance (h : G.PlainCubic) (u v : D → ℚ) :=
  Admissible h v ∧ ∀ S, Bottleneck h u S → cut (net h) v S = 1

theorem advance_iff (hp : G.PlanarBridgeless) (g : Admissible h u)
    (p : Bottleneck h u U) (l : Integral (net h) v) :
    Advance h u v ↔ Restrained h (tilt (borderSize G U) u) v := by
  constructor
  · intro t S o e
    rcases (rigid_iff hp g p o).mp e with b|b
    · exact on_three t.1 o b
    exact t.2 S b
  intro t
  refine ⟨⟨l,?_⟩,fun S d => t _ d.odd ((rigid_iff hp g p d.odd).mpr (.inr d))⟩
  intro S o e
  apply t S o
  rw [third_cut] at e
  have f : (borderSize G S : ℚ) = 3 := by linarith
  exact (rigid_iff hp g p o).mpr (.inl (by exact_mod_cast f))

lemma has_edge {L : Type} [Fintype L] {q : L → ℚ} {A : L → D → ℚ}
    (t : Ensemble (net h) w L q A) (p : 0 < w x) : ∃ i, q i ≠ 0 ∧ A i x = 1 := by
  by_contra n
  have e : w x = 0 := by
    rw [←t.mean]
    apply Finset.sum_eq_zero
    intro i _
    by_cases d : q i = 0
    · rw [d,zero_mul]
    rw [((t.valid i d).binary x).resolve_right (fun b => n ⟨i,d,b⟩),mul_zero]
  exact p.ne' e

theorem rechoose (hp : G.PlanarBridgeless) (g : Admissible h u)
    (p : Bottleneck h u U) (x : D) : ∃ v, Advance h u v ∧ v x = 1 := by
  obtain ⟨I,fi,q,A,t⟩ := (attain_price hp g.1 p).2.2
  obtain ⟨i,l,e⟩ := has_edge t (tilt_pos (three_edges h hp p.odd) g.1 x)
  exact ⟨_,(advance_iff hp g p (t.valid _ l)).mpr (fun _ => t.tight_on l),e⟩

end Marginal

end Xinghan.Plane
