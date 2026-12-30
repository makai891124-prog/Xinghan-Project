import RimProbeStarHalf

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

theorem FiveCap.sealed (h : FiveCap L Q S x p) (d : pentExit L p = 0) :
    SealedDisk (allEdges L) p (validRows (allEdges L)) := by
  have u : ringShift p 0 = p := by funext j; exact congrArg p (zero_add j)
  refine ⟨u ▸ h.disk 0,?_,?_,?_⟩
  · apply any_union
    intro b g m y
    rw [single_switch_eq]
    exact table_stable L _ m _ (.inl ⟨b,y,rfl⟩)
  · intro f a c
    by_contra r
    have s : spareColour L p :=
      ⟨f,rim_rows.mp a,c,fun j e => r ⟨j,e.symm⟩⟩
    obtain ⟨i,g⟩ := spare_twin h.rim s
    have v := (twin_weight h.rim i).mp g
    rw [none_of_pent_zero d i] at v
    exact (lt_irrefl _ v)
  exact fun σ f m => rim_rows.mpr (fun _ _ e => σ.injective.ne ((rim_rows.mp m) e))

theorem FiveCap.edge_count (h : FiveCap L Q S x p) (d : pentExit L p = 0)
    (a : L (p 0) v) (b : L (p 1) v) :
    oneMark L p 0 = 2 * (rimSplit (validRows (allEdges L)) p lockB v q2).card := by
  have r := h.sealed d
  have u : ringShift p 0 = p := by funext j; exact congrArg p (zero_add j)
  have i : bothEnds (allEdges L) p v :=
    ⟨.inr (via_all.mpr (.inl a)),.inr (via_all.mpr (.inl b))⟩
  have j := r.twice i (fun _ k => ⟨rim_rows.mp k a,rim_rows.mp k b⟩)
  rw [oneMark,u]
  have u₁ : pentCount L p (false,true) =
      ((holdRim (validRows (allEdges L)) p lockB).card:ℤ) := by
    unfold pentCount weightAt holdRim lockB
    congr 3
  rw [u₁,j]
  simp

end Frontier

end Xinghan.Plane
