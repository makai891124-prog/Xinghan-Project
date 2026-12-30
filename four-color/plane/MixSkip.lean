import MixPivot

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

/-- Within the old matching, a fraction 1/d remains in the new one.
    The specified ports may lie on different cuts. -/
theorem skip (hp : G.PlanarBridgeless) (g : Admissible h u)
    (p : Bottleneck h u U) (B : Finset D) (old : ∀ x ∈ B, u x = 1)
    (r : B.card < borderSize G U) :
    ∃ v, Advance h u v ∧ ∀ x ∈ B, v x = 0 := by
  obtain ⟨I,fi,q,A,t⟩ := (attain_price hp g.1 p).2.2
  have z := three_edges h hp p.odd
  have k : (∑ i, q i * ∑ x ∈ B, A i x) < 1 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [t.mean]
    have a : (B.card:ℚ) < borderSize G U := by exact_mod_cast r
    have b : (3:ℚ) ≤ borderSize G U := by exact_mod_cast z
    calc
      _ = ∑ _x ∈ B, 1/(borderSize G U:ℚ) :=
        Finset.sum_congr rfl (fun x y => tilt_one z (old x y))
      _ < 1 := by
        rw [Finset.sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_lt_iff₀ (by linarith)]
        linarith
  obtain ⟨i,b,e⟩ := t.below k
  have l := t.valid _ b
  refine ⟨_,(advance_iff hp g p l).mpr (fun _ => t.tight_on b),?_⟩
  intro x j
  exact (l.binary x).resolve_right (fun a => e.not_ge
    (a.ge.trans (Finset.single_le_sum (fun y _ => l.nn y) j)))

theorem skip_below (hp : G.PlanarBridgeless) (g : Admissible h u)
    (p : Bottleneck h u U) (B : Finset D) (old : ∀ x ∈ B, u x = 1)
    (r : B.card < borderSize G U) :
    ∃ v, Advance h u v ∧ ∀ S, idle h v S = 0 → ∀ x ∈ B, ¬ crossesCut G S x := by
  obtain ⟨v,k,t⟩ := skip hp g p B old r
  exact ⟨_,k,fun _ s _ i j =>
    zero_ne_one ((t _ i).symm.trans (blocked_on k.1.1 s j))⟩

end Marginal

end Xinghan.Plane
