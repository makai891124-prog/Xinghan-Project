import RimProbePentRebuild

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

theorem FiveCap.budget (h : FiveCap L Q S x p) (s : Fin 5) :
    PentBudget (pentLevel L p s) (pairMark L p) := by
  refine ⟨pair_bound L p,fun i => ?_⟩
  rw [h.level_constant s (i+4)]
  unfold pentLevel
  rw [(by decide : ∀ j : Fin 5, j+4+1 = j) i,(by decide : ∀ j : Fin 5, j+4+3 = j+2) i]
  have b : 0 ≤ oneMark L p (i+4) := pent_never_negative _ _ _
  omega

theorem FiveCap.decode (h : FiveCap L Q S x p) (s : Fin 5) :
    CommonDeck (pairMark L p) (oneMark L p)
      (emptyMin (pentLevel L p s) (pentExit L p))
      (wheelMin (pentLevel L p s) (pentExit L p)) := by
  apply (common_deck_iff (B := oneMark L p) (A := pairMark L p)
    (m := pentLevel L p s) (fun i => h.level_constant i s)).mpr
  exact (h.budget s).pack

theorem FiveCap.no_empty_iff (h : FiveCap L Q S x p) :
    (∃ w, CommonDeck (pairMark L p) (oneMark L p) 0 w) ↔
      pentBlock L p ≤ 3 * pentExit L p := by
  have v (w : ℤ) : CommonDeck (pairMark L p) (oneMark L p) 0 w ↔
      PentDeck (pentLevel L p 0) (pairMark L p) 0 w :=
    common_deck_iff (fun i => h.level_constant i 0)
  rw [show (∃ w, CommonDeck (pairMark L p) (oneMark L p) 0 w) ↔
    (∃ w, PentDeck (pentLevel L p 0) (pairMark L p) 0 w) from exists_congr v]
  rw [(h.budget 0).no_empty]
  change pentLevel L p 0 ≤ pentExit L p ↔ _
  have a := h.level_mass 0
  omega

end Frontier

end Xinghan.Plane
