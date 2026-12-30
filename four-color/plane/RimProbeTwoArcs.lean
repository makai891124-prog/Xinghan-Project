import RimProbeArcOpen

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

def localAgreement (R : V → V → Prop) (x : V) (p : Fin 5 → V) (s : Fin 5) :=
  ∀ i j, pivotAllowed i s → pivotAllowed j s →
    oneMark (contractAt R x (p s)) p i = oneMark (contractAt R x (p s)) p j

lemma FullFan.test_at (hr : Neighbours R) (h : FullFan R x p) (s : Fin 5) :
    localAgreement R x p s ↔ ∀ i j, pivotAllowed i s → pivotAllowed j s →
      oneMark (omitAt R x) p i = oneMark (omitAt R x) p j := by
  constructor <;> intro a i j d e
  · rw [←h.same_marks hr d,←h.same_marks hr e]
    exact a i j d e
  rw [h.same_marks hr d,h.same_marks hr e]
  exact a i j d e

lemma two_pivots (s : Fin 5) :
    (pivotAllowed (nxt s) s ∧ pivotAllowed (nxt s) (nxt s)) ∧
    ∀ i, pivotAllowed i s ∨ pivotAllowed i (nxt s) := by
  revert s
  unfold pivotAllowed
  decide

theorem FullFan.two_agree (hr : Neighbours R) (h : FullFan R x p) (s : Fin 5) :
    localAgreement R x p s ∧ localAgreement R x p (nxt s) ↔
    ∀ i j, oneMark (omitAt R x) p i = oneMark (omitAt R x) p j := by
  rw [h.test_at hr s,h.test_at hr (nxt s)]
  refine ⟨?_,fun a => ⟨fun i j _ _ => a i j,fun i j _ _ => a i j⟩⟩
  rintro ⟨a,b⟩
  obtain ⟨⟨r,v⟩,w⟩ := two_pivots s
  have f (i) : oneMark (omitAt R x) p i = oneMark (omitAt R x) p (nxt s) :=
    (w i).elim (fun k => a _ _ k r) (fun k => b _ _ k v)
  exact fun i j => (f i).trans (f j).symm

/-- Only two consecutive contractions are needed. -/
theorem FullFan.two_arc_test (hr : Neighbours R) (g : Drawn R) (k : CoversNames R S)
    (h : FullFan R x p) (s : Fin 5) :
    CanUse R Quad ↔ opensAt R x p s ∨ ¬localAgreement R x p s ∨
      ¬localAgreement R x p (nxt s) := by
  have v := h.failure_iff hr g k s
  rw [← h.two_agree hr s] at v
  tauto

end Frontier

end Xinghan.Plane
