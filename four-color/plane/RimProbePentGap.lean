import RimProbePentLevel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}

variable {a₀ b₀ : Fin 5 → Hue} {D : Fin 5 → Prop} {T : Tables V}
variable {p₁ p₂ : Fin 5 → V}

variable [Fintype V]

lemma pent_five_sum (a : Fin 5 → ℤ) (s : Fin 5) :
    ∑ i, a i = a s + a (s+1) + a (s+2) + a (s+3) + a (s+4) := by
  rw [← shift_five_mass a s]
  rw [show (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  rw [zero_add,add_comm 1 s,add_comm 2 s,add_comm 3 s,add_comm 4 s]
  abel

def pentGap (L : V → V → Prop) (p : Fin 5 → V) (i : Fin 5) : ℤ :=
  pairMark L p i + pairMark L p (i+2) + pairMark L p (i+4) - oneMark L p i

theorem pent_gap_difference (L : V → V → Prop) (p : Fin 5 → V) (i : Fin 5) :
    pentGap L p i = pentExit L p - pentLevel L p i := by
  unfold pentGap pentExit pentLevel
  rw [pent_five_sum _ i]
  omega

theorem FiveCap.five_gaps (h : FiveCap L Q S x p) (i : Fin 5) :
    5 * pentGap L p i = 3 * pentExit L p - pentBlock L p := by
  rw [pent_gap_difference]
  have a := h.level_mass i
  omega

/-- The five-site inequality can be tested at a single chord. No assertion
    that the inequality holds for arbitrary caps is needed or made. -/
theorem FiveCap.gap_test (h : FiveCap L Q S x p) (i : Fin 5) :
    pentBlock L p ≤ 3 * pentExit L p ↔
    oneMark L p i ≤ pairMark L p i + pairMark L p (i+2) + pairMark L p (i+4) := by
  have a := h.five_gaps i
  unfold pentGap at a
  omega

end Frontier

end Xinghan.Plane
