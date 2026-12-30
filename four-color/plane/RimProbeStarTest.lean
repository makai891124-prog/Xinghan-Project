import RimProbeStarMask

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

def fiveSheet (L : V → V → Prop) (p y : Fin 5 → V) (w r : Fin 5 → Hue) :=
  (edgeMask (validRows (allEdges L)) p y w r).card

theorem FiveCap.sheet_symmetry (h : FiveCap L Q S x p) (d : pentExit L p = 0)
    {y : Fin 5 → V} (k : ∀ i, L (p i) (y i) ∧ L (p (i+1)) (y i)) (w r : Fin 5 → Hue) :
    fiveSheet L p y w r = fiveSheet L p y w (flipMask w r) := by
  by_cases a : ∃ f, Kempe.Proper L f ∧ f ∘ p = w
  · obtain ⟨f,t,rfl⟩ := a
    exact (h.all_exchange d t).mask_eq (fun i =>
      ⟨.inr (via_all.mpr (.inl (k i).1)),.inr (via_all.mpr (.inl (k i).2))⟩) r
  have b : holdRim (validRows (allEdges L)) p w = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro g m
    obtain ⟨v,j⟩ := Finset.mem_filter.mp m
    exact a ⟨g,rim_rows.mp v,j⟩
  simp only [fiveSheet,edgeMask,b,Finset.filter_empty]

theorem FullFan.exit_by_sheet (a : Neighbours R) (b : Drawn R) (c : CoversNames R S)
    (h : FullFan R x p) {y : Fin 5 → V}
    (k : ∀ i, R (p i) (y i) ∧ R (p (i+1)) (y i) ∧ y i ≠ x)
    (w r : Fin 5 → Hue)
    (t : fiveSheet (omitAt R x) p y w r ≠ fiveSheet (omitAt R x) p y w (flipMask w r)) :
    CanUse R Quad := by
  have q : FiveCap (omitAt R x) R S x p :=
    ⟨a,b,c,h.omission a,h.spoke,fun _ _ e => e.2.2,fun _ _ e => ⟨e.1,e.2.1⟩⟩
  by_contra v
  have m (i) : p i ≠ x := (a.diff _ _ (h.spoke i)).symm
  have d : pentExit (omitAt R x) p = 0 :=
    le_antisymm (le_of_not_gt (mt (h.exit_total a).mpr v))
      (Finset.sum_nonneg (fun i _ => pair_bound _ _ i))
  exact t (q.sheet_symmetry d (fun i => ⟨⟨m _,(k i).2.2,(k i).1⟩,
    ⟨m _,(k i).2.2,(k i).2.1⟩⟩) w r)

end Frontier

end Xinghan.Plane
