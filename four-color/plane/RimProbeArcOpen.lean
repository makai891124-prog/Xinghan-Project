import RimProbeArcRecovery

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

theorem FullFan.arc_iff (hr : Neighbours R) (h : FullFan R x p) (s : Fin 5) :
    0 < pairMark (omitAt R x) p s ↔
    alternating (contractAt R x (p s)) (p (s+1)) (p (s+2)) (p (s+3)) (p (s+4)) := by
  refine ⟨h.at_spoke hr s,?_⟩
  rintro ⟨f,q,a,b⟩
  have m := contraction_keeps hr q
  apply (twin_weight (h.omission hr) s).mp
  have j : spot (f ∘ p) s := by
    simp only [spot,comp_apply,nxt,add_assoc]
    exact a
  have k : spot (f ∘ p) (nxt s) := by
    simp only [spot,comp_apply,nxt,add_assoc]
    exact b
  exact ⟨f,m,next_spots ((h.omission hr).good m) j k⟩

def opensAt (R : V → V → Prop) (x : V) (p : Fin 5 → V) (s : Fin 5) :=
  alternating (contractAt R x (p s)) (p (s+1)) (p (s+2)) (p (s+3)) (p (s+4))

theorem FullFan.opens (hr : Neighbours R) (h : FullFan R x p) :
    CanUse R Quad ↔ ∃ i, opensAt R x p i := by
  rw [h.exit_iff hr]
  exact exists_congr (h.arc_iff hr)

theorem FullFan.failure_iff (hr : Neighbours R) (g : Drawn R) (k : CoversNames R S)
    (h : FullFan R x p) (s : Fin 5) :
    ¬CanUse R Quad ↔ ¬opensAt R x p s ∧
      ∀ i j, oneMark (omitAt R x) p i = oneMark (omitAt R x) p j := by
  rw [h.recovery hr g k s,h.arc_iff hr s,not_or]
  refine and_congr Iff.rfl ⟨fun d i j => by_contra fun e => d ⟨i,j,e⟩,?_⟩
  rintro a ⟨i,j,d⟩
  exact d (a i j)

end Frontier

end Xinghan.Plane
