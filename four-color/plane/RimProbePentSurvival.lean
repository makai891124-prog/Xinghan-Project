import RimProbePentDecode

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

theorem FullFan.exit_total (hr : Neighbours R) (h : FullFan R x p) :
    CanUse R Quad ↔ 0 < pentExit (omitAt R x) p := by
  rw [h.exit_iff hr]
  let a := pairMark (omitAt R x) p
  have b (j) : 0 ≤ a j := pair_bound _ _ _
  change (∃ i, 0 < a i) ↔ 0 < ∑ i, a i
  constructor
  · rintro ⟨i,r⟩
    rw [pent_five_sum _ i]
    have v := b (i+1)
    have w := b (i+2)
    have y := b (i+3)
    have z := b (i+4)
    omega
  intro t
  by_contra g
  have q : (∑ i, a i) ≤ 0 := Finset.sum_nonpos fun j _ =>
    le_of_not_gt fun y => g ⟨j,y⟩
  omega

/-- It suffices that the unavoidable number of empty slots be strictly
    below the entire level. For this equivalence the stronger condition
    of being able to remove all empty slots is not required. -/
theorem FullFan.deck_exit (hr : Neighbours R) (g : Drawn R) (k : CoversNames R S)
    (h : FullFan R x p) (s : Fin 5) :
    CanUse R Quad ↔ ∃ e w, CommonDeck (pairMark (omitAt R x) p)
      (oneMark (omitAt R x) p) e w ∧ e < pentLevel (omitAt R x) p s := by
  let L := omitAt R x
  have y := h.cap_of_drawing hr g k
  have t : PentBudget (pentLevel L p s) (pairMark L p) := y.budget s
  rw [h.exit_total hr]
  change 0 < pentExit L p ↔ ∃ e w, CommonDeck (pairMark L p) (oneMark L p)
    e w ∧ e < pentLevel L p s
  constructor
  · intro b
    have a : 2 * pentExit L p ≤ 5 * pentLevel L p s := t.sum_cap
    refine ⟨_,_,y.decode s,?_⟩
    change emptyMin (pentLevel L p s) (pentExit L p) < _
    unfold emptyMin
    omega
  rintro ⟨e,w,d,b⟩
  have z := ((common_deck_iff (A := pairMark L p) (B := oneMark L p)
    (m := pentLevel L p s) (fun i => y.level_constant i s)).mp d).minimal.1
  change emptyMin (pentLevel L p s) (pentExit L p) ≤ e at z
  unfold emptyMin at z
  omega

end Frontier

end Xinghan.Plane
