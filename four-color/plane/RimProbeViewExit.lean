import RimProbeViewForm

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

theorem FiveCap.views (h : FiveCap L Q S x p) (d : pentExit L p = 0)
    {y : Fin 5 → V} (k : ∀ i, L (p i) (y i) ∧ L (p (i+1)) (y i)) :
    FiveViews (allEdges L) p y (validRows (allEdges L)) :=
  ⟨h.shift_sealed d,fun i => ⟨.inr (via_all.mpr (.inl (k i).1)),
    .inr (via_all.mpr (.inl (k i).2))⟩,fun _ r i =>
    ⟨(rim_rows.mp r (k i).1).symm,(rim_rows.mp r (k i).2).symm⟩⟩

theorem FullFan.closed_views (a : Neighbours R) (b : Drawn R) (c : CoversNames R S)
    (h : FullFan R x p) {y : Fin 5 → V}
    (k : ∀ i, R (p i) (y i) ∧ R (p (i+1)) (y i) ∧ y i ≠ x)
    (v : ¬ CanUse R Quad) : FiveViews (allEdges (omitAt R x)) p y (holes R x) := by
  have q : FiveCap (omitAt R x) R S x p :=
    ⟨a,b,c,h.omission a,h.spoke,fun _ _ e => e.2.2,fun _ _ e => ⟨e.1,e.2.1⟩⟩
  have m (i) : p i ≠ x := (a.diff _ _ (h.spoke i)).symm
  have d : pentExit (omitAt R x) p = 0 :=
    le_antisymm (le_of_not_gt (mt (h.exit_total a).mpr v))
      (Finset.sum_nonneg (fun i _ => pair_bound _ _ i))
  exact q.views d (fun i => ⟨⟨m _,(k i).2.2,(k i).1⟩,
    ⟨m _,(k i).2.2,(k i).2.1⟩⟩)

theorem FullFan.exit_by_form (a : Neighbours R) (b : Drawn R) (c : CoversNames R S)
    (h : FullFan R x p) {y : Fin 5 → V}
    (k : ∀ i, R (p i) (y i) ∧ R (p (i+1)) (y i) ∧ y i ≠ x)
    (w : Fin 5 → ℤ) (e : (∑ i, w i) = 0 ∨ (∑ i, w i) = 1)
    (t : 0 < outerForm (holes R x) p y w) : CanUse R Quad := by
  by_contra u
  exact (not_lt_of_ge ((h.closed_views a b c k u).hypermetric w e)) t

end Frontier

end Xinghan.Plane
