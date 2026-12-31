import RimProbeApartReturn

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

/-- Total size of the three cuts. Sites where both sides are
    reachable contribute three rather than one. -/
lemma gate_cuts (C : Finset S) (U W : S → Prop) :
    (C.filter U).card + (C.filter W).card + (C.filter fun i => U i ↔ W i).card =
      C.card + 2 * (C.filter fun i => U i ∧ W i).card := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i C h ih =>
    by_cases p : U i <;> by_cases q : W i <;>
      simp [Finset.filter_insert,h,p,q] at * <;> omega

end Frontier

end Xinghan.Plane
