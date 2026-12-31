import RimProbeApartCycle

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

/-- The vertex is forced whenever the remainder of this colour record is fixed. -/
def alwaysSees (R : V → V → Prop) (i : S) :=
  ∀ z : S → Hue, edgeLegal (arcPorts R S) z → fullSight R z i

def forcesHere (R : V → V → Prop) (i : S) :=
  ∀ z t : S → Hue, edgeLegal (arcPorts R S) z → edgeLegal (arcPorts R S) t →
    (∀ j, j ≠ i → z j = t j) → z i = t i

lemma alwaysSees.unique (m : Neighbours R) (k : alwaysSees R i) : forcesHere R i := by
  intro f g b c d
  by_contra e
  obtain ⟨w,h,u⟩ := k f b _ e
  have j : w ≠ i := fun r => m.diff _ _ h (congrArg Subtype.val r.symm)
  exact (arcPorts.proper m).mp c _ _ h (u.symm.trans (d _ j))

lemma forcesHere.complete (m : Neighbours R) (k : forcesHere R i) : alwaysSees R i := by
  intro f b a e
  by_contra n
  push Not at n
  have h := k f _ b (edgeLegal.change m b i _ n)
    (fun _ u => (Function.update_of_ne u _ _).symm)
  exact e (h.trans (Function.update_self _ _ _))

theorem alwaysSees.iff (m : Neighbours R) : alwaysSees R i ↔ forcesHere R i :=
  ⟨alwaysSees.unique m,forcesHere.complete m⟩

end Frontier

end Xinghan.Plane
