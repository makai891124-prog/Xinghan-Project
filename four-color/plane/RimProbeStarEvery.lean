import RimProbeStarRotated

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

theorem FiveCap.shift_sealed (h : FiveCap L Q S x p) (d : pentExit L p = 0)
    (s : Fin 5) :
    SealedDisk (allEdges L) (ringShift p s) (validRows (allEdges L)) := by
  have z := h.sealed d
  refine ⟨h.disk s,z.flex,fun f m c => ?_,z.rename⟩
  obtain ⟨i,e⟩ := z.full f m c
  refine ⟨i-s,?_⟩
  simpa only [comp_apply,ringShift,show s+(i-s) = i by simp] using e

theorem FiveCap.all_exchange (h : FiveCap L Q S x p) (d : pentExit L p = 0)
    (r : Kempe.Proper L f) :
    Across (allEdges L) p (validRows (allEdges L)) (f ∘ p) (f ∘ p) (edgeFlip (f ∘ p)) := by
  obtain ⟨s,σ,b⟩ := full_pattern (h.rim.good r) ((h.sealed d).full _ (rim_rows.mpr r))
  apply Across.backshift s
  rw [b]
  exact (h.shift_sealed d s).exchange_names σ

theorem FiveCap.exchange_row (h : FiveCap L Q S x p) (d : pentExit L p = 0)
    (r : Kempe.Proper L f) :
    ∃ g : V → Hue, Kempe.Proper L g ∧ g ∘ p = f ∘ p ∧
      ∀ i v, L (p i) v → L (p (i+1)) v → g v ≠ f v := by
  obtain ⟨F,_,k⟩ := h.all_exchange d r
  obtain ⟨a,b,e⟩ := k _ (rim_rows.mpr r) rfl
  refine ⟨F f,rim_rows.mp a,b,fun i v c t => ?_⟩
  rw [e i v ⟨.inr (via_all.mpr (.inl c)),.inr (via_all.mpr (.inl t))⟩]
  exact spareFlip_moves _ _ _ (h.rim.good r i) (r c).symm (r t).symm

end Frontier

end Xinghan.Plane
