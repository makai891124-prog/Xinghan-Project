import RimProbeApartSense

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

variable {C : Finset S}

variable {r : Fin 5 → S} {a₀ : Hue}

def comesBack (R : V → V → Prop) (z t : S → Hue) (i : S) :=
  ∃ j, connect (forceArc R z t) i j ∧ forceArc R z t j i

lemma keepsArcs.except_root (h : ¬ comesBack R z t i) :
    keepsArcs R z t (fun j => connect (forceArc R z t) i j ∧ j ≠ i) := by
  rintro u v ⟨a,_⟩ e
  exact ⟨connect_trans a (connect_of_rel e),fun p => h ⟨u,a,p ▸ e⟩⟩

/-- Compare the closure of a root with the same closure without the
    root itself. If no positive return exists both sets are closed. -/
theorem forcesHere.loop (m : Neighbours R) (k : forcesHere R i)
    (a : edgeLegal (arcPorts R S) z) (b : edgeLegal (arcPorts R S) t)
    (d : z i ≠ t i) : comesBack R z t i := by
  by_contra p
  let U := connect (forceArc R z t) i
  let W := fun j => U j ∧ j ≠ i
  have r := copyOn.valid m a b (keepsArcs.except_root p)
  have s := copyOn.valid m a b (keepsArcs.reachable R z t i)
  have c (j : S) (h : j ≠ i) : copyOn z t W j = copyOn z t U j := by
    simp [copyOn,W,h]
  have e : copyOn z t W i = copyOn z t U i := k _ _ r s c
  rw [copyOn.in_set (show U i from connect_refl _),
      copyOn.out_set (show ¬ W i from fun h => h.2 rfl)] at e
  exact d e

end Frontier

end Xinghan.Plane
