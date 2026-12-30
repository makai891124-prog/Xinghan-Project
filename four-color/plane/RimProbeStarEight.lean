import RimProbeStarBlank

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

theorem FiveCap.blank_split (h : FiveCap L Q S x p) (v : V) (y : v ≠ x) :
    ∀ f ∈ rimSplit (validRows (allEdges L)) p lockB v q2, ∀ c : Hue,
      resetAt f x c ∈ rimSplit (validRows (allEdges L)) p lockB v q2 := by
  intro f e c
  obtain ⟨m,b⟩ := Finset.mem_filter.mp e
  obtain ⟨a,d⟩ := Finset.mem_filter.mp m
  have q : Kempe.Proper L (resetAt f x c) := by
    intro i j s
    simpa only [resetAt,ite_eq_right (h.miss i j s).1,ite_eq_right (h.miss i j s).2]
      using (rim_rows.mp a) s
  have r : resetAt f x c ∘ p = lockB := by
    funext i
    have t : p i ≠ x := (h.simple.diff _ _ (h.spoke i)).symm
    simpa only [comp_apply,resetAt,ite_eq_right t] using congrFun d i
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨rim_rows.mpr q,r⟩,by
    simpa only [resetAt,ite_eq_right y] using b⟩

theorem FiveCap.eight (h : FiveCap L Q S x p) (d : pentExit L p = 0)
    (a : L (p 0) v) (b : L (p 1) v) :
    oneMark L p 0 =
    8 * ((rimSplit (validRows (allEdges L)) p lockB v q2).filter (fun f => f x = q0)).card := by
  have e := free_slot_four (h.blank_split v (h.miss _ _ a).2)
  rw [h.edge_count d a b,e]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  rw [← mul_assoc]
  rfl

end Frontier

end Xinghan.Plane
