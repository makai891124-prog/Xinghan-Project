import RimProbeStarEight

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

theorem FullFan.eight_multiple (z : MaximalNet R S) (h : FullFan R x p) :
    ∃ k : ℤ, 0 < k ∧ ∀ i, oneMark (omitAt R x) p i = 8 * k := by
  obtain ⟨q,g⟩ := h.all_joints z
  have n := g 1
  have a : omitAt R x (p 0) (q 1) :=
    ⟨(z.simple.diff _ _ (h.spoke _)).symm,n.2,n.1.1⟩
  have b : omitAt R x (p 1) (q 1) :=
    ⟨(z.simple.diff _ _ (h.spoke _)).symm,n.2,n.1.2⟩
  have d : pentExit (omitAt R x) p = 0 :=
    le_antisymm (le_of_not_gt (mt (h.exit_total z.simple).mpr z.failure))
      (Finset.sum_nonneg (fun i _ => pair_bound _ _ i))
  have e := (h.as_cap z.toCriticalNet).eight d a b
  refine ⟨_,?_,fun i => (h.one_number z.toCriticalNet i 0).trans e⟩
  have r := h.first_positive z.toCriticalNet
  rw [e] at r
  exact pos_of_mul_pos_right r (by decide)

end Frontier

end Xinghan.Plane
