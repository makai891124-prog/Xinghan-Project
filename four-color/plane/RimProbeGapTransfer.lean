import RimProbeGapEars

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

variable {z : Hue} {D : V → V → Prop}
variable {q : Fin 5 → V}

variable [Fintype V]

variable {S₂ : Finset V} {Q₂ : V → V → Prop}

theorem FiveCap.coupled (h : FiveCap L Q S x p) (k : FiveCap D Q₂ S₂ y q)
    (e : chordTable L p = chordTable D q)
    (u : ∀ f ∈ chordTable L p, f (p 2) ≠ f (q 2)) :
    pentBlock L p + pentBlock D q + 5 * (pairMark L p 2 + pairMark D q 2)
      ≤ 3 * (pentExit L p + pentExit D q) := by
  have t := coupled_floor h.rim k.rim e u
  have a := h.five_gaps 0
  have b := k.five_gaps 0
  omega

theorem FiveCap.alternative (h : FiveCap L Q S x p) (k : FiveCap D Q₂ S₂ y q)
    (e : chordTable L p = chordTable D q)
    (u : ∀ f ∈ chordTable L p, f (p 2) ≠ f (q 2)) :
    (∃ w, CommonDeck (pairMark L p) (oneMark L p) 0 w) ∨
    (∃ w, CommonDeck (pairMark D q) (oneMark D q) 0 w) := by
  rw [h.no_empty_iff,k.no_empty_iff]
  have g := h.coupled k e u
  have d := pair_bound L p 2
  have s := pair_bound D q 2
  omega

theorem FiveCap.reverse_surplus (h : FiveCap L Q S x p) (k : FiveCap D Q₂ S₂ y q)
    (e : chordTable L p = chordTable D q)
    (u : ∀ f ∈ chordTable L p, f (p 2) ≠ f (q 2)) (a : pentExit L p = 0) :
    pentLevel L p 0 + pentLevel D q 0 + pairMark D q 2 ≤ pentExit D q := by
  have g := coupled_floor h.rim k.rim e u
  rw [pent_gap_difference,pent_gap_difference] at g
  have d := pair_bound L p 2
  omega

end Frontier

end Xinghan.Plane
